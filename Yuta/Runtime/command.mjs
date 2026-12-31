// A tool can answer 1 (grep does). Use 3 when there was no answer.
export function run(reason, label, main) {
  try { main(); }
  catch (e) {
    console.error(`${label}: ${reason(e)}`);
    process.exitCode = 3;
  }
}
