import {readdirSync,readFileSync} from "node:fs";
const {Context,createDefaultRegistry,createDefaultSystemContext,parseAndEvaluate,formatValue}=await import(process.env.RAT+"/rix/src/index.js");
const s={context:new Context(),registry:createDefaultRegistry(),systemContext:createDefaultSystemContext()};
const run=code=>formatValue(parseAndEvaluate(code,s),{context:s.context});
run('.Config.Number({= display="/" })');
let n=0;
for(const file of readdirSync("stages").filter(p=>p.endsWith(".rix")).sort()){
  const src=readFileSync("stages/"+file,"utf8");
  try{run(src)}catch(e){console.error(file,e.message);process.exitCode=1;continue}
  for(const [,query,want] of src.matchAll(/^##\? (.+) => (.+)$/gm)){
    n++;
    try{const got=run(query); if(got!==want)throw Error(got+" expected "+want)}
    catch(e){console.error(file,query,e.message);process.exitCode=1}
  }
}
console.log(n+" stage checks");
