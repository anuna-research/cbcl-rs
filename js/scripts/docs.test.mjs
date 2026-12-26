import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdtemp, readFile, writeFile, mkdir, symlink, rm } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';
import test from 'node:test';
import * as cbcl from '@anuna/cbcl';
import * as object from '@anuna/cbcl/object';
import * as view from '@anuna/cbcl/view';

const root = fileURLToPath(new URL('../../', import.meta.url));
const guide = await readFile(join(root, 'js/README.md'), 'utf8');
const tutorial = await readFile(join(root, 'docs/tutorials/lunch-vote.md'), 'utf8');

function snippet(markdown, label, language) {
  const marker = '<!-- runnable: ' + label + ' -->\n```' + language + '\n';
  const start = markdown.indexOf(marker);
  assert.notEqual(start, -1, label);
  const end = markdown.indexOf('\n```', start + marker.length);
  assert.notEqual(end, -1, label);
  return markdown.slice(start + marker.length, end);
}

test('documented SDK imports and reading and state functions are public exports', () => {
  const modules = { '@anuna/cbcl': cbcl, '@anuna/cbcl/object': object, '@anuna/cbcl/view': view };
  for (const [, names, entry] of guide.matchAll(/import\s*\{([^}]+)\}\s*from '(@anuna\/cbcl(?:\/(?:object|view))?)'/g)) {
    for (const name of names.split(',').map(n => n.trim())) {
      assert.ok(Object.hasOwn(modules[entry], name), entry + ' export ' + name);
    }
  }
  for (const task of ['Read an S-expression', 'Work with state frames']) {
    const row = guide.split('\n').find(line => line.startsWith('| ' + task + ' |'));
    assert.ok(row, task);
    for (const [, name] of row.matchAll(/`([\w]+)`/g)) assert.equal(typeof cbcl[name], 'function', name);
  }
});

function blocks(markdown, language) {
  return markdown.split('```' + language + '\n').slice(1).map(part => part.split('\n```')[0]);
}

test('the guide runs the Node examples with the documented dialects and outputs', async t => {
  const cwd = await mkdtemp(join(tmpdir(), 'cbcl-guide-'));
  t.after(() => rm(cwd, { recursive: true, force: true }));
  await mkdir(join(cwd, 'node_modules/@anuna'), { recursive: true });
  await symlink(join(root, 'js'), join(cwd, 'node_modules/@anuna/cbcl'), 'dir');
  const page = name => readFile(join(root, 'docs/guide', name + '.md'), 'utf8');
  const run = async (name, source) => {
    await writeFile(join(cwd, name), source);
    return execFileSync(process.execPath, [name], { cwd, encoding: 'utf8' }).trimEnd();
  };
  const poll = blocks(await page('dialects'), 'cbcl')[0];
  await writeFile(join(cwd, 'lunch-vote.cbcl'), poll);
  const pollPage = await page('poll');
  const [start, copy] = blocks(pollPage, 'sh');
  const output = blocks(pollPage, 'text')[0];
  assert.equal(output, blocks(await page('quick-start'), 'text')[0]);
  for (const commands of [start, copy]) {
    assert.equal(execFileSync('sh', ['-eu', '-c', commands], { cwd, encoding: 'utf8' }).trimEnd(), output);
  }
  const diagnostics = await page('diagnostics');
  await writeFile(join(cwd, 'poll.cbcl'), poll.replace('(max-list 24)', '(max-list 1)'));
  assert.throws(() => execFileSync('sh', ['-eu', '-c', blocks(diagnostics, 'sh')[0]], {
    cwd, encoding: 'utf8', stdio: 'pipe',
  }), error => error.stderr.includes(blocks(diagnostics, 'text').at(-1)));
  const [greeting] = blocks(await page('javascript'), 'js');
  assert.equal(await run('greeting.mjs', greeting), 'greeting');
  const host = await page('js-host');
  const [receiver, receive] = blocks(host, 'js');
  assert.equal(await run('receive.mjs', receiver), blocks(host, 'text')[0]);
  await run('authenticate.mjs', receive + `
    import assert from 'node:assert/strict';
    import { ThreadStore } from '@anuna/cbcl/object';
    const inbox = new ThreadStore();
    const signed = { canonical: '(tell @team "Lunch?" :thread "friday")', signer: '@alice' };
    await assert.rejects(receive(signed, () => { throw Error('bad signature'); }, inbox));
    assert.equal(inbox.messages('friday').length, 0);
    await receive(signed, envelope => envelope, inbox);
    assert.equal(inbox.messages('friday').length, 1);
  `);
  const protocols = await page('protocols');
  const shipment = blocks(protocols, 'cbcl').find(src => src.startsWith('(define shipment-check '));
  await writeFile(join(cwd, 'shipment-check.cbcl'), shipment);
  assert.equal(await run('shipment-trace.mjs', blocks(protocols, 'js')[0]), blocks(protocols, 'text')[0]);
});

test('the SDK examples run together and the typed view compiles', async t => {
  const cwd = await mkdtemp(join(tmpdir(), 'cbcl-sdk-docs-'));
  t.after(() => rm(cwd, { recursive: true, force: true }));
  await mkdir(join(cwd, 'node_modules/@anuna'), { recursive: true });
  await symlink(join(root, 'js'), join(cwd, 'node_modules/@anuna/cbcl'), 'dir');
  const examples = blocks(guide, 'js');
  assert.equal(examples.length, 9);
  const [api, poll, file, view, types, mount, operation, approvals, checkpoint] = examples;
  const run = async (file, source, checks = '') => {
    await writeFile(join(cwd, file), source + "\nimport assert from 'node:assert/strict';\n" + checks);
    return execFileSync(process.execPath, [file], { cwd, encoding: 'utf8' }).trimEnd();
  };
  await run('api.mjs', api, "assert.ok(shape.ok); assert.match(address, /^f1220/);");
  await run('poll.mjs', poll, 'assert.equal(state.tally.Sushi, 1); assert.equal(outbox.length, 1);');
  assert.equal(await run('file.mjs', file), 'true decimal');
  assert.equal(await run('view.mjs', view, 'export { presentation };'), 'true');
  await run('types.mjs', types);
  await writeFile(join(cwd, 'view.mts'), blocks(guide, 'ts')[0]);
  execFileSync(join(root, 'js/node_modules/.bin/tsc'), ['--strict', '--allowJs', '--noEmit',
    '--target', 'ES2022', '--module', 'NodeNext', 'view.mts'], { cwd, stdio: 'inherit' });
  await run('mount.mjs', mount, `
    import { ThreadStore, createRuntime } from '@anuna/cbcl/object';
    import { presentation } from './view.mjs';
    import { poll } from './poll.mjs';
    let disposed = false;
    const dispose = await mount(presentation, {
      object: poll, thread: 'lunch-1', store: new ThreadStore(), me: () => '@me',
      getRuntime: () => createRuntime(poll.dialect), send: () => true,
      storage: { getItem: () => null, setItem() {} }, clockKey: 'test',
      executor: { mount: () => ({ project() {}, dispose() { disposed = true; } }) },
      onError: assert.fail,
    });
    dispose();
    assert.ok(disposed);
  `);
  await run('operation.mjs', operation, "assert.ok(grants.operations['clipboard.writeText']);");
  await run('approvals.mjs', approvals);
  await writeFile(join(cwd, 'fixture.json'), await readFile(join(root, 'test-vectors/checkpoints/sdk.json')));
  await run('checkpoint.mjs', checkpoint, `
    import { readFile } from 'node:fs/promises';
    const fixture = JSON.parse(await readFile('fixture.json', 'utf8'));
    const state = resume(fixture.context, Buffer.from(fixture.certificate, 'hex'), fixture.step);
    assert.deepEqual(state.items, { shape: 'after' });
  `);
});

test('the lunch-vote tutorial produces its documented output with the edited dialect', async t => {
  const tmp = await mkdtemp(join(tmpdir(), 'cbcl-vote-docs-'));
  t.after(() => rm(tmp, { recursive: true, force: true }));
  const output = execFileSync('sh', ['-eu', '-c', snippet(tutorial, 'lunch-vote', 'sh')], {
    cwd: root, env: { ...process.env, TMPDIR: tmp }, encoding: 'utf8',
  });
  const expected = tutorial.match(/Expected output:\n\n```text\n([^]*?)\n```/);
  assert.ok(expected);
  assert.equal(output.trimEnd(), expected[1]);
});

test('generated dialect declarations type-check SDK view authors and reject invalid intents', async t => {
  const cwd = await mkdtemp(join(tmpdir(), 'cbcl-view-types-'));
  t.after(() => rm(cwd, { recursive: true, force: true }));
  await mkdir(join(cwd, 'node_modules/@anuna'), { recursive: true });
  await symlink(join(root, 'js'), join(cwd, 'node_modules/@anuna/cbcl'), 'dir');
  const source = await readFile(join(root, 'dialects/lunch-vote.cbcl'), 'utf8');
  const poll = await view.generateViewTypes(source);
  await writeFile(join(cwd, 'poll.d.mts'), poll);
  const contract = await object.defineContract({ name: 'typed-colours',
    types: { colour: object.t.oneOf({ keyword: 'red' }, { keyword: 'blue' }) },
    verbs: { open: { after: ['begin'] }, paint: { after: ['open'], fields: { shade: object.optional('colour') } } },
    state: { paints: object.c.count('paint') } });
  const colours = await view.generateViewTypes(contract);
  assert.equal(colours, await view.generateViewTypes(contract.dialect));
  await writeFile(join(cwd, 'colours.d.mts'), colours);
  await writeFile(join(cwd, 'consumer.mts'), `
    import { defineView } from '@anuna/cbcl/view';
    import type { Render } from './poll.mjs';
    import type { Render as Paint } from './colours.mjs';
    declare const dialect: string;
    const render: Render = (state, host) => {
      host.emit('vote', { choice: 'Soup' });
      // @ts-expect-error vote requires choice
      host.emit('vote');
      // @ts-expect-error opener belongs to the host
      host.emit('propose', {});
      // @ts-expect-error clock belongs to the host
      host.emit('vote', { choice: 'Soup', clock: 'x' });
      // @ts-expect-error choice is a string
      host.emit('vote', { choice: true });
      // @ts-expect-error no such projection
      return state.missing;
    };
    await defineView({ contract: dialect, view: render });
    const paint: Paint = (state, host) => {
      host.emit('paint');
      host.emit('paint', { shade: { keyword: 'red' } });
      // @ts-expect-error shade is a named one-of
      host.emit('paint', { shade: { keyword: 'pink' } });
      return state.paints.toFixed();
    };
    await defineView({ contract: dialect, view: paint });
  `);
  execFileSync(process.execPath, [join(root, 'js/node_modules/typescript/bin/tsc'), '--strict', '--noEmit',
    '--target', 'ES2022', '--module', 'NodeNext', 'consumer.mts'], { cwd, stdio: 'inherit' });
});
