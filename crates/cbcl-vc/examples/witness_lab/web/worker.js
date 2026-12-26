import init, {example, sign} from './lab.js';

let review;
const ready = init();
self.onmessage = async ({data}) => {
  const {id, source, org, scenario, panel, credential} = data;
  try {
    await ready;
    if (data.init) {
      self.postMessage({id, composed: example(true), single: example(false)});
      return;
    }
    // Keep the previous signed conversation intact if a draft cannot be installed.
    const next = source == null ? review : sign(source, org, scenario);
    const result = JSON.parse(next.replay(panel, credential));
    if (next !== review) {
      review?.free();
      review = next;
    }
    self.postMessage({id, ...result, messages: JSON.parse(review.messages())});
  } catch (error) {
    self.postMessage({id, error: String(error)});
  }
};
