// launch.mjs TOOL [--from FILE] [--to FILE] [--chunk N] [ARGUMENT]
import { open } from "./open.mjs";
import { run } from "../../Yuta/Runtime/command.mjs";
import { reason } from "../../Yuta/Runtime/values.mjs";
import { turns } from "../../Yuta/Runtime/loop.mjs";
import { tool } from "../../Yuta/Runtime/tool.mjs";

const [base, ...args] = process.argv.slice(2);
run(reason, base, () => tool(turns, open(base), args));
