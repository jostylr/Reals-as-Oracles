import "./bundle.mjs";
import {readFileSync} from "node:fs";
import {chapters,lessons,readLessons} from "./material.mjs";
const read=file=>readFileSync(file,"utf8");
const pages=[];
for(const [file,answers,through] of [["lessons","solutions",0],["graphs","graph-solutions",19],["projects","project-solutions",23]]){
  const solutions=read(answers+".md").trim().split(/^## /m).slice(1);
  const items=file==="lessons"?lessons:readLessons(file+".md");
  if(items.length!==solutions.length)throw Error("Missing solutions for "+file);
  items.forEach((l,i)=>{
    if(!solutions[i].startsWith(l.heading+"\n"))throw Error(l.heading);
    const resolution=solutions[i].split("\n\n").slice(file==="lessons"?2:1)[0].trim();
    const id=l.heading.split(" ")[0];
    pages.push({...l,id,through:through||i,rows:[],...(!through?chapters[i]:{}),resolution});
  });
}
const root=process.env.RAT;
const licenses=[...new Set(["rix","core","shelf/ratmath"].map(p=>read(root+"/"+p+"/LICENSE").trim()))].join("\n\n");
const data=JSON.stringify({pages,licenses}).replaceAll("<","\\u003c");
const result=read("tools/page.html")
  .replace("/*APP*/",()=>read("tools/page.js"))
  .replace("/*DATA*/",()=>data)
  .replace("/*WORKER*/",()=>readFileSync("build/worker.js").toString("base64"));
await Bun.write("build/Measure-Lab.html",result);
console.log(pages.length+" lessons, "+chapters.reduce((n,c)=>n+c.rows.length,0)+" example pairs");
