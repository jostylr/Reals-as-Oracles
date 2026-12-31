import {readFileSync,readdirSync} from "node:fs";
const read=p=>readFileSync(p,"utf8").trim();
export const chapters=readdirSync("..").filter(f=>/^(?:ch\d\d|app[A-D])-(?!problems).*tex$/.test(f)).map(f=>{
  const id=f.split("-")[0].replace(/^(ch|app)/,""),tex=read("../"+f);
  const title=tex.match(/\\chapter\{(.+?)\}/)[1].replace("--","–");
  const rows=[];
  for(const [,block] of tex.matchAll(/\\begin\{rix\}([\s\S]*?)\\end\{rix\}/g)){
    for(const line of block.trim().split("\\\\")){
      const [input,want]=line.trim().split(" & ");
      const rx=input.replaceAll("\\textasciicircum{}","^").replaceAll("\\textasciitilde{}","~").replaceAll("\\#","#");
      if(!/^[0-9 #.+*:/^~()\-]+$/.test(rx)||!want)throw Error(line);
      rows.push({rx,js:"R`"+rx+"`",want});
    }
  }
  return {id,title,rows,stage:read("stages/"+id+".rix")};
}).sort((a,b)=>a.id.localeCompare(b.id));
export function readLessons(source){
  return read(source).split(/^## /m).slice(1).map(unit=>{
    const [heading,intro,,rx,rxNote,,js,jsNote,,task,,question]=unit.trim().split(/\n\n/);
    if(!question || !rx.startsWith("```rix") || !js.startsWith("```js"))throw Error("Malformed lesson "+heading);
    const code=s=>s.split("\n").slice(1,-1).join("\n");
    return {heading,intro,rx:code(rx),rxNote,js:code(js),jsNote,task,question};
  });
}
export const lessons=readLessons("lessons.md");
if(lessons.length!==chapters.length || lessons.some((l,i)=>l.heading!==chapters[i].id+" · "+chapters[i].title))throw Error("Book and companion disagree");
