// A tool behind HTTP. The body of the request is what it reads, and what it
// writes is the body of the response. Its own number is in `yuta-exit`: a tool
// can answer 1 without a failure (grep does).
const encoder = new TextEncoder();
const page = 65536;

// The answers are those of the command on standard input and output: Commit has
// nothing to do, and Discard cannot take back what was written.
export async function answer(turns, machine, arg, stream) {
  const reader = stream?.getReader();
  let rest = new Uint8Array();
  const written = [];
  const say = (maker, ...fields) => ({ maker, fields });
  const requests = {
    async Read() {
      while (!rest.length) {
        const { done, value } = reader ? await reader.read() : { done: true };
        if (done) return say("Eof");
        rest = value;
      }
      const data = rest.subarray(0, page);
      rest = rest.subarray(page);
      return say("Got", data);
    },
    Write(data) { written.push(data); return say("Done"); },
    Commit: () => say("Done"),
    Discard: () => say("Failed"),
  };
  // An isolate has 128 MB for all of its requests, so move the state early.
  const loop = turns(machine, encoder.encode(arg), 1n << 23n);
  let step = loop.next();
  while (!step.done) {
    const { maker, fields } = step.value;
    if (!Object.hasOwn(requests, maker)) throw new Error("nobody can answer this");
    let reply;
    try { reply = await requests[maker](...fields); }
    catch { reply = say("Failed"); }
    step = loop.next(reply);
  }
  // A tool may stop before the end of what it was given.
  await reader?.cancel().catch(() => {});
  return { code: step.value.code, written };
}

export async function serve(turns, open, request) {
  const arg = new URL(request.url).searchParams.get("arg") ?? "";
  const { code, written } = await answer(turns, open(), arg, request.body);
  return new Response(new Blob(written), {
    headers: { "content-type": "application/octet-stream", "yuta-exit": String(code) },
  });
}
