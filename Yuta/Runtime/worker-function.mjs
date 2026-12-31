// A function behind HTTP: one call for each nonempty line of the body, with tabs
// between inputs, and one line for each answer.
import { forEachCall, Refused } from "./text.mjs";

export async function serve(one, request) {
  const text = await request.text();
  const answers = [];
  try {
    forEachCall(one, text, answer => answers.push(answer + "\n"));
    return new Response(answers.join(""));
  } catch (e) {
    if (e instanceof Refused) return new Response(e.message + "\n", { status: 400 });
    throw e;
  }
}
