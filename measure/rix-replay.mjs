// Evaluate one RiX expression per input line in a shared session and print each
// result in the exact fraction view. Usage: bun rix-replay.mjs /path/to/rix < lines
const root = process.argv[2] ?? new URL("../../rix", import.meta.url).pathname;
const { Context, createDefaultRegistry, createDefaultSystemContext, parseAndEvaluate, formatValue } =
  await import(`${root}/src/index.js`);
const session = { context: new Context(), registry: createDefaultRegistry(), systemContext: createDefaultSystemContext() };
parseAndEvaluate('.Config.Number({= display="/" })', session);
const lines = (await Bun.stdin.text()).split("\n").filter((line) => line.trim());
for (const line of lines) console.log(formatValue(parseAndEvaluate(line, session), { context: session.context }));
