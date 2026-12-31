// The outside of the loop as a command: files and streams of Node.js.
import fs from "node:fs";

export function tool(turns, machine, rest, stdin = 0) {
  const options = { "--from": undefined, "--to": undefined, "--chunk": "65536" };
  while (Object.hasOwn(options, rest[0])) {
    const key = rest.shift();
    if (!rest.length) throw new Error(`give a value after ${key}`);
    options[key] = rest.shift();
  }
  if (rest[0] === "--") rest.shift();
  if (rest.length > 1) throw new Error("give at most one argument");
  if (!/^[1-9][0-9]*$/.test(options["--chunk"])) throw new Error("give a positive size after --chunk");
  const { "--from": source, "--to": target } = options;

  // Our own file, while there is one, and the file that others see.
  const temp = target && `${target}.yuta-part`;
  let mine = null;
  let broken = false;
  const ready = () => {
    if (broken) throw new Error("a write failed before");
    mine ??= fs.openSync(temp, "wx");
  };
  const clear = () => {
    if (mine === null) return;
    fs.closeSync(mine);
    mine = null;
    fs.rmSync(temp, { force: true });
    broken = false;
  };

  try {
    const input = source === undefined ? stdin : fs.openSync(source, "r");
    if (target !== undefined) ready();
    const chunk = Buffer.alloc(Number(options["--chunk"]));
    const say = (maker, ...fields) => ({ maker, fields });

    // What each request does. What throws is answered with `Failed`.
    const requests = {
      Read() {
        const n = fs.readSync(input, chunk);
        return n === 0 ? say("Eof") : say("Got", chunk.subarray(0, n));
      },
      Write(data) {
        if (target !== undefined) ready();
        for (let at = 0; at < data.length;) {
          const n = fs.writeSync(mine ?? 1, data, at);
          if (!n) throw new Error("write made no progress");
          at += n;
        }
        return say("Done");
      },
      Commit() {
        if (target === undefined) return say("Done");
        ready();
        let reply = "Done";
        try { fs.renameSync(temp, target); }
        catch {
          // A failed rename only confirms failure if our file is still there.
          if (fs.existsSync(temp)) return say("Failed");
          reply = "Silent";
        }
        const fd = mine;
        mine = null;
        try { fs.closeSync(fd); } catch { reply = "Silent"; }
        return say(reply);
      },
      // What was written to a stream cannot be taken back.
      Discard() {
        if (target === undefined) return say("Failed");
        clear();
        return say("Done");
      },
    };

    // How much is used before the state is moved. Tests make it small.
    const room = BigInt(process.env.YUTA_ROOM ?? 1 << 26);
    const loop = turns(machine, Buffer.from(rest[0] ?? ""), room);
    let step = loop.next();
    while (!step.done) {
      const { maker, fields } = step.value;
      if (!Object.hasOwn(requests, maker)) throw new Error("nobody can answer this");
      let reply;
      try { reply = requests[maker](...fields); }
      catch (e) {
        // World has no reply for an unsuccessful Discard.
        if (maker === "Discard") throw e;
        if (maker === "Write" && mine !== null) broken = true;
        reply = say("Failed");
      }
      step = loop.next(reply);
    }
    process.exitCode = step.value.code;
    clear();
    if (process.env.YUTA_MEMORY) console.error(`${step.value.most} bytes of memory`);
  } catch (e) {
    try { clear(); } catch { /* Report the first error. */ }
    throw e;
  }
}
