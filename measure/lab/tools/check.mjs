import {compute} from "./engines.mjs";
import {chapters,readLessons} from "./material.mjs";
import assert from "node:assert/strict";

// Read the printed rational endpoints independently of both calculator parsers.
function parse(s){
  const [a,b="1"]=s.split("/");
  if(!a.includes("."))return [BigInt(a),BigInt(b)];
  return [BigInt(a.replace(".","")),10n**BigInt(a.split(".")[1].length)];
}
function sameValue(actual,expected,input){
  const values=actual.split(":"),wanted=expected.split(":");
  assert.equal(values.length,wanted.length,input);
  values.forEach((s,i)=>{
    const [p,q]=parse(s),[r,t]=parse(wanted[i]);
    assert.ok(q>0n && t>0n && p*t===r*q,input+" produced "+actual+" instead of "+expected);
  });
}
let n=0;
let index="# Worked examples in both calculators\n\nThese entries come from the book’s RiX tables. Each JavaScript expression uses the R tag in RatCalc. Keep spaces around interval operations or add parentheses. The printed endpoints appear in the last column.\n";
for(const {id,rows,title} of chapters){
  if(!rows.length)continue;
  index+="\n## "+id+" · "+title+"\n\n| RiX | RatCalc JavaScript | Book |\n|---|---|---|\n";
  for(const row of rows){
    for(const key of ["rx","js"]){
      sameValue(compute(key,row[key]).exact,row.want,row[key]);
      n++;
    }
    index+="| `"+row.rx+"` | `` "+row.js+" `` | `"+row.want+"` |\n";
  }
}
console.log(n+" exact textbook replays");
if(process.argv.includes("--write"))await Bun.write("worked.md",index);
else assert.ok(await Bun.file("worked.md").text()===index,"Regenerate worked.md with --write");
let demos=0;
for(const filename of ["lessons.md","projects.md","graphs.md"]){
  for(const {heading,rx,js} of readLessons(filename)){
    for(const [key,code] of Object.entries({rx,js})){
      const a=compute(key,code);
      if(code.includes(".plot.")||code.includes("graphics.sceneSVG"))assert.match(a.svg,/<svg /);
      else assert.ok(a.text && a.text!=="_",heading);
      console.log(heading.split(" ")[0],key,(a.svg?"plot":a.text).slice(0,95));
      demos++;
    }
  }
}
console.log(demos+" calculator demonstrations");
