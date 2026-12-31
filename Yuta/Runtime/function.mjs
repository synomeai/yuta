// A function as a command. `one` answers one call.
import fs from "node:fs";
import { forEachCall } from "./text.mjs";

export function calls(one, inputs, stdin) {
  if (inputs.length === 1 && inputs[0] === "-") {
    forEachCall(one, fs.readFileSync(stdin, "utf8"), console.log);
  } else console.log(one(inputs));
}
