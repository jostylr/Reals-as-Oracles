// Compile the reading pages and the standalone lab into one local HTML file.
// The published edition keeps separate URLs and loads the worker on demand.
import {readFileSync,readdirSync} from "node:fs";
const docs="../../docs/",read=f=>readFileSync(docs+f,"utf8");
function route(url){
  const [file,anchor]=url.replace(/^\.\.\//,"").split("#");
  if(file==="index.html"||!file)return anchor||"home";
  if(file==="book.html")return anchor||"book";
  if(file==="measure-lab.html")return anchor||"lab";
  return "essay-"+file.split("/").at(-1).slice(0,-5);
}
const files=["index.html","book.html",...readdirSync(docs+"papers").filter(f=>f.endsWith(".html")).map(f=>"papers/"+f)];
const views=files.map(file=>{
  const html=read(file);
  const body=html.match(/<body>([\s\S]*?)<\/body>/)[1]
    .replace(/<script src=.*?<\/script>/g,"")
    .replace(/href="(?!https:)([^"]+)"/g,(_,url)=>'href="#'+route(url)+'"');
  const title=html.match(/<title>(.*?)<\/title>/)[1];
  return '<div hidden data-view="'+route(file)+'" data-title="'+title+'">'+body+'</div>';
}).join("\n");
const switcher=`function showReader(){
  const hash=location.hash.slice(1)||"home";
  const target=hash==="papers"?"home":hash.startsWith("ch")?"book":hash;
  const views=document.querySelectorAll("[data-view]");
  const active=Array.from(views).find(v=>v.dataset.view===target);
  document.getElementById("read-style").disabled=!active;
  document.getElementById("lab-style").disabled=Boolean(active);
  document.getElementById("workshop").hidden=Boolean(active);
  for(const v of views)v.hidden=v!==active;
  if(!active)return false;
  document.title=active.dataset.title;
  if(target!==hash && document.getElementById(hash))document.getElementById(hash).scrollIntoView();
  else window.scrollTo(0,0);
  return true;
}`;
const lab=readFileSync("build/Measure-Lab.html","utf8");
const merged=lab
  .replace("<style>",()=>'<style>[hidden]{display:none!important}</style><style id="read-style">'+read("assets/site.css")+'</style><style id="lab-style">')
  .replace("<body><aside>",()=>'<body>'+views+'<div id="workshop" hidden><aside><a class="home" href="#home">← Overview</a><a class="home" href="#book">Book guide</a>')
  .replace("const $=sel=>document.querySelector(sel);",'const $=sel=>document.getElementById("workshop").querySelector(sel);')
  .replace("function render(){",()=>switcher+"\nfunction render(){")
  .replace("workers.clear();main.replaceChildren();","workers.clear();main.replaceChildren();if(showReader())return;")
  .replace("location.hash.slice(1)||notebook.last",'location.hash==="#lab"?notebook.last:location.hash.slice(1)')
  .replace("</body>",()=>'</div><script>\n'+read("assets/ruler.js")+'\n</script></body>');
await Bun.write("build/Reals-as-Oracles.html",merged);
