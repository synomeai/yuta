// A function as a command. `one` answers one call.
import fs from "node:fs";

export function calls(one, inputs, stdin) {
  if (inputs.length === 1 && inputs[0] === "-") {
    for (const line of fs.readFileSync(stdin, "utf8").split("\n"))
      if (line) console.log(one(line.split("\t")));
  } else console.log(one(inputs));
}
