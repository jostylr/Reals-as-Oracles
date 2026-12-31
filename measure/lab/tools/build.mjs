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
const script=read("tools/notebook.js")+"\n"+read("tools/page.js").replace("/*TRANSFER*/",()=>read("tools/transfer.js"));
const base=read("tools/page.html").replace("/*DATA*/",()=>data);
const result=base.replace("/*APP*/",()=>script)
  .replace("/*WORKER*/",()=>readFileSync("build/worker.js").toString("base64"));
await Bun.write("build/Measure-Lab.html",result);
if(process.argv.includes("--site")){
  const site=base.replace("worker-src blob:", "worker-src 'self' blob:")
    .replace("script-src 'unsafe-inline' 'unsafe-eval' blob:", "script-src 'self'")
    .replace('<aside>', '<aside><a class="home" href="index.html">← Overview</a><a class="home" href="book.html">Book guide</a>')
    .replace('id="engine"', 'id="engine" data-worker="assets/measure-worker.js"')
    .replace("/*WORKER*/","")
    .replace("<script>/*APP*/</script>",'<script src="assets/lab.js"></script>');
  await Bun.write("../../docs/measure-lab.html",site);
  await Bun.write("../../docs/assets/lab.js",script);
  await Bun.write("../../docs/assets/measure-worker.js",Bun.file("build/worker.js"));
}
console.log(pages.length+" lessons, "+chapters.reduce((n,c)=>n+c.rows.length,0)+" example pairs");
