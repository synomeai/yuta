// The outside loop, without the outside: it yields each request and is resumed
// with the reply. Its constructors come from the declarations of System.
export function* turns({ functions, wasm, putBytes, put, get, move, call }, arg, room) {
  const { args: [stateType, replyType] } = functions["Tool.next"];
  const { result: turnType } = functions["Tool.turn"];
  let most = 0n;
  let limit = room;
  let state = call("Tool.start", ...putBytes(arg));
  for (;;) {
    const turn = get(turnType, call("Tool.turn", ...state));
    if (turn.maker === "Stop") {
      const code = Number(turn.fields[0]);
      return { code, most: most > wasm.top.value ? most : wasm.top.value };
    }
    const reply = yield turn.fields[0];
    // What this round used is free after it, but for the state that is left.
    if (wasm.top.value > limit) {
      if (wasm.top.value > most) most = wasm.top.value;
      state = move(stateType, state);
      // A state that is large by itself is not moved at every round.
      limit = 2n * wasm.top.value > room && room > 0n ? 2n * wasm.top.value : room;
    }
    state = call("Tool.next", ...state, ...put(replyType, reply));
  }
}
