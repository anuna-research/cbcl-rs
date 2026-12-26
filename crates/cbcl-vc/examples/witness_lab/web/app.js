const $ = id => document.getElementById(id)
const views = [...document.querySelectorAll('nav button')]
const worker = new Worker('./worker.js', {type: 'module'})
const notes = {
  valid: 'The issuer signed a credential for the reviewer.',
  second: 'Issuer B signed the credential for the reviewer.',
  expired: 'Valid until 1 July 2026, exclusive.',
  holder: 'The subject key belongs to the editor.',
  signature: 'The issuer signature has been altered.',
  accreditation: 'The issuer signed a claim with accredited set to false.',
}
const summaries = {
  Valid: 'Review admitted to paper-42.',
  Unknown: 'Review pending. No state change.',
  Invalid: 'Review rejected.',
}
const icons = {Valid:'tick', Unknown:'time', Invalid:'cross'}
let examples, active, result, pending, serial = 0, replays = 0
const make = (tag, text = '', className = '') => {
  const el = document.createElement(tag)
  el.className = className
  el.textContent = text
  return el
}
function icon(id) {
  const svg = document.createElementNS('http://www.w3.org/2000/svg', 'svg')
  const use = document.createElementNS(svg.namespaceURI, 'use')
  use.setAttribute('href', '#' + id)
  svg.setAttribute('aria-hidden', 'true')
  svg.append(use)
  return svg
}
function view(name) {
  for (const button of views) {
    const match = button.dataset.view === name
    $(button.dataset.view).hidden = !match
    if (match) button.setAttribute('aria-current', 'page')
    else button.removeAttribute('aria-current')
  }
  if (name === 'play') draw()
}
for (const b of views) b.onclick = () => view(b.dataset.view)
$('fileName').onclick = () => view('dialect')
$('help').onclick = () => $('guide').showModal()
$('close').onclick = () => $('guide').close()
$('guide').onclick = e => {
  if (e.target !== $('guide')) return
  const r = e.target.getBoundingClientRect()
  if (e.clientX < r.left || e.clientX > r.right || e.clientY < r.top || e.clientY > r.bottom) e.target.close()
}

function preset(source) {
  return source === examples.composed ? 'composed' : source === examples.single ? 'single' : 'custom'
}
function draft(source) {
  $('source').value = source
  $('preset').value = preset(source)
  $('draftError').hidden = true
}
$('preset').onchange = e => draft(examples[e.target.value])
$('source').oninput = () => {
  $('preset').value = preset($('source').value)
  $('draftError').hidden = true
}
$('undo').onclick = () => draft(active)
$('loadFile').onclick = () => $('upload').click()
$('upload').onchange = async e => {
  const file = e.target.files[0]
  if (!file) return
  e.target.value = ''
  try {
    if (file.size > 16384) throw new Error('Use a journal file of at most 16 KiB.')
    draft(await file.text())
  } catch (err) {
    error('draftError', err.message)
  }
}
function error(id, message) {
  $(id).textContent = message
  $(id).hidden = false
}
let toastTimer
function toast(message) {
  clearTimeout(toastTimer)
  $('toast').textContent = message
  $('toast').hidden = false
  toastTimer = setTimeout(() => $('toast').hidden = true, 2300)
}
for (const button of document.querySelectorAll('[data-copy]')) button.onclick = async () => {
  try {
    const text = button.dataset.copy === 'source' ? $('source').value : JSON.stringify({dialect: active, ...result.messages}, null, 2)
    await navigator.clipboard.writeText(text)
    toast('Copied to clipboard')
  } catch {
    toast('Copy unavailable. Select the text to copy it.')
  }
}

function field(parent, title, value) {
  parent.append(make('div', title, 'field'), make('pre', value))
}
function envelope(title, item) {
  const section = make('details')
  const top = make('summary', title)
  top.append(icon('chevron'))
  section.append(top)
  field(section, 'Message address', item.address)
  field(section, 'Signed CBCL', item.message)
  field(section, 'Ed25519 signature', item.signature)
  return section
}
function messages(data) {
  $('envelopes').replaceChildren(
    make('h3','Dialect hash'), make('code',data.hash,'hash'),
    envelope('Editor nomination', data.root), envelope('Reviewer act', data.review),
  )
}

function row(title, detail, verdict) {
  const section = make('details')
  const top = make('summary')
  const symbol = make('span', '', 'icon ' + verdict)
  symbol.append(icon(icons[verdict]))
  const body = make('span', title)
  body.append(make('span', ' · ' + verdict, 'sr'), make('small', detail))
  top.append(symbol, body, icon('chevron'))
  section.append(top)
  return section
}
function step(call) {
  const vc = call.language === 'w3c-researcher-same-key-v1'
  const spindle = call.language === 'spindle'
  const issuer = call.policy.match(/\(issuer "([^"]+)"\)/)?.[1]
  const issuers = [...examples.composed.matchAll(/\(issuer "([^"]+)"\)/g)].map(m => m[1])
  const name = ['Issuer A','Issuer B'][issuers.indexOf(issuer)]
  const title = vc ? 'Credential' + (name ? ' · ' + name : '') : spindle ? 'Spindle' : call.language
  let detail = call.reason || call.verdict
  if (call.verdict === 'Valid') {
    if (vc) detail = 'Issuer, subject key and eligibility verified.'
    if (spindle) detail = active === examples.composed ? 'Sydney is on the panel.' : 'The theory supports the query.'
  } else if (detail.startsWith('the theory neither')) {
    detail = active === examples.composed ? 'No panel fact for Melbourne.' : call.reason
  } else if (detail === 'The pinned package is unavailable.') {
    detail = 'The exact verifier is unavailable.'
  } else {
    detail = detail.charAt(0).toUpperCase() + detail.slice(1)
  }
  const section = row(title, detail, call.verdict)
  field(section, 'Verifier · ' + call.verdict, call.language)
  field(section, 'Policy', call.policy)
  field(section, 'Pin', call.pin)
  if (call.reason) field(section, 'Verifier diagnostic', call.reason)
  return section
}
function render(data, action) {
  const {verdict, calls, count} = data
  const same = data.messages.review.address === result?.messages.review.address
  result = data
  const mode = preset(active)
  $('fileName').querySelector('span').textContent = {
    composed:'composed-review.cbcl', single:'credentialed-review.cbcl', custom:'custom-journal.cbcl',
  }[mode]
  $('intro').textContent = {
    composed:'The reviewer needs panel membership and a credential from either trusted issuer.',
    single:'The reviewer needs a credential from Issuer A. This dialect has no panel check.',
    custom:'Your witness clause sets the required checks. Each verifier runs the policy in its lang call.',
  }[mode]
  const address = data.messages.review.address
  $('reviewId').querySelector('code').textContent = address.slice(0,11) + '…' + address.slice(-8)
  $('reviewId').title = address
  for (const [id, used, hint] of [
    ['panel', data.usesPanel, 'Panel membership'],
    ['credential', data.usesCredential, 'Issuer and reviewer key'],
  ]) {
    $(id).disabled = !used
    $(id).closest('label').classList.toggle('inactive', !used)
    $(id + 'Hint').textContent = used ? hint : 'Package unused by this dialect'
  }
  $('scenarioNote').textContent = notes[$('scenario').value]
  $('banner').dataset.verdict = verdict
  $('badge').replaceChildren(icon(icons[verdict]))
  $('verdict').textContent = verdict
  $('summary').textContent = summaries[verdict]
  $('count').textContent = calls.length + ' of ' + count + ' calls'
  const signatures = row('Signed messages', 'Editor and reviewer signatures verified.', 'Valid')
  field(signatures, 'Nomination address', data.messages.root.address)
  field(signatures, 'Review address', data.messages.review.address)
  $('calls').replaceChildren(signatures, ...calls.map(step))
  if (calls.length < count) {
    const note = mode === 'composed' && verdict === 'Valid' ?
      'Issuer A passed, so CBCL skipped Issuer B.' :
      'A decisive result skipped the remaining ' + (count - calls.length === 1 ? 'call.' : 'calls.')
    $('calls').append(make('p', note, 'caption skipped'))
  }
  replays = same && action === 'replay' ? replays + 1 : 0
  $('replayNote').textContent = replays ? 'Replay ' + replays + ' · Same messages, ' + verdict.toLowerCase() + ' verdict.' :
    'Run the same signed messages again.'
  messages(data.messages)
  draw()
}

function busy(value) {
  for (const id of ['options','replay','apply','reset','preset','undo','loadFile','source']) $(id).disabled = value
  $('play').setAttribute('aria-busy', String(value))
}
function run(action) {
  const source = action === 'replay' ? null : action === 'apply' ? $('source').value :
    action === 'reset' ? examples.composed : active
  pending = {action, source}
  busy(true)
  $('error').hidden = $('draftError').hidden = true
  worker.postMessage({
    id:++serial, source, org:document.querySelector('input[name=org]:checked').value,
    scenario:$('scenario').value, panel:$('panel').checked, credential:$('credential').checked,
  })
}
worker.onmessage = ({data}) => {
  if (data.id !== serial) return
  if (data.error) {
    if (examples) busy(false)
    if (pending?.action === 'apply') {
      error('draftError', data.error)
      $('draftError').scrollIntoView({block:'nearest'})
    } else error('error', data.error)
    return
  }
  if (data.composed) {
    examples = data
    run('reset')
    return
  }
  busy(false)
  const {source, action} = pending
  if (action === 'reset' || action === 'apply') {
    active = source
    draft(active)
    view('play')
    if (action === 'apply') {
      toast('Dialect applied')
      window.scrollTo(0, 0)
    }
  }
  render(data, action)
}
worker.onerror = () => error('error', 'Could not load the verifier. Reload this page to try again.')
$('options').onchange = e => run(e.target.type === 'checkbox' ? 'replay' : 'sign')
$('apply').onclick = () => run('apply')
$('replay').onclick = () => run('replay')
$('reset').onclick = () => {
  document.querySelector('[value="Sydney"]').checked = true
  $('scenario').value = 'valid'
  $('panel').checked = $('credential').checked = true
  run('reset')
}
busy(true)
worker.postMessage({init:true,id:serial})

// A point mesh carries the verdict colour across the receipt.
function draw() {
  const canvas = $('pattern')
  const {width:w,height:h} = canvas.getBoundingClientRect()
  if (!w || !h) return
  const scale = Math.min(devicePixelRatio || 1, 2)
  canvas.width = w * scale
  canvas.height = h * scale
  const ctx = canvas.getContext('2d')
  ctx.scale(scale,scale)
  ctx.fillStyle = getComputedStyle($('banner')).getPropertyValue('--tone')
  for (let i = 0; i <= 58; i++) {
    const t = i / 58
    const x = w * (0.43 + t * 0.59)
    for (let j = 0; j <= 29; j++) {
      const f = j / 29
      const y = h * (.18 + f * .83 + .24 * Math.sin(6*t + 3*f) + .14*Math.cos(9*t - 2*f))
      ctx.globalAlpha = Math.min(.88, t*t * 1.15) * (.55 + .45 * Math.sin(4*f))
      ctx.beginPath()
      ctx.arc(x,y,(.6+t*.88)*Math.min(1,w/460),0,Math.PI*2)
      ctx.fill()
    }
  }
}
new ResizeObserver(draw).observe($('banner'))
