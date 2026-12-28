// A function behind HTTP: one call for each nonempty line of the body, with tabs
// between inputs, and one line for each answer.
export async function serve(one, request) {
  const lines = (await request.text()).split("\n").filter((line) => line);
  try { return new Response(lines.map((line) => one(line.split("\t")) + "\n").join("")); }
  catch (e) {
    if (e instanceof Refused) return new Response(e.message + "\n", { status: 400 });
    throw e;
  }
}
