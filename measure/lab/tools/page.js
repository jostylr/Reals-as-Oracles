"use strict";
const $=sel=>document.querySelector(sel);
const {pages,licenses}=JSON.parse($("#material").textContent);
const main=$("article"),nav=$("nav"),picker=$("select");
const chapters=pages.filter(p=>p.stage);
const workerURL=$("#engine").dataset.worker || URL.createObjectURL(new Blob([Uint8Array.from(atob($("#engine").textContent),c=>c.charCodeAt(0))],{type:"text/javascript"}));
/*TRANSFER*/
const edits=notebook.edits;
const workers=new Set();
function add(parent,tag,text,cls){
  const el=document.createElement(tag);
  if(cls)el.className=cls;
  if(text)el.textContent=text;
  parent.append(el);
  return el;
}
function prose(parent,text,cls){
  const el=add(parent,"p","",cls);
  text.split("`").forEach((s,i)=>i%2?add(el,"code",s):el.append(s));
}
function fold(parent,label){
  const el=add(parent,"details");
  add(el,"summary",label);
  return el;
}
function editor(parent,label,engine,initial,key,prefix="",description=""){
  const section=add(parent,"section");
  add(section,"h3",label);
  const input=add(section,"textarea");
  input.setAttribute("aria-label",label+" source");
  input.spellcheck=false;
  input.autocapitalize="off";
  input.value=edits.get(key)??initial;
  input.rows=Math.max(3,Math.min(19,input.value.split("\n").length+Math.ceil(input.value.length/77)));
  input.oninput=()=>notebook.change(key,input.value===initial?null:input.value);
  const actions=add(section,"div","","bar");
  const run=add(actions,"button","Run","run");
  const reset=add(actions,"button","Reset");
  const output=add(section,"output");
  output.setAttribute("aria-live","polite");
  let worker,timer;
  function stop(){
    clearTimeout(timer);
    if(worker){worker.terminate();workers.delete(worker);worker=null}
    run.textContent="Run";
  }
  reset.onclick=()=>{stop();input.value=initial;notebook.change(key,null);output.replaceChildren()};
  function show({text,svg,error}){
    stop();
    output.replaceChildren();
    output.className=error?"bad":"";
    if(svg){
      const image=add(output,"img");
      image.alt="Graph from the "+label+" expression above. "+description;
      image.src="data:image/svg+xml;charset=utf-8,"+encodeURIComponent(svg);
    }else add(output,"pre",error||text||"Done");
  }
  run.onclick=()=>{
    if(worker){show({error:"Stopped"});return}
    output.textContent="Running…";run.textContent="Stop";
    try{
      worker=new Worker(workerURL);workers.add(worker);
      worker.onmessage=e=>show(e.data);
      worker.onerror=e=>show({error:e.message||"Worker unavailable. Try a standalone browser."});
      timer=setTimeout(()=>show({error:"Stopped after 30 seconds. Try fewer steps or a smaller window."}),30000);
      worker.postMessage({engine,src:prefix+input.value});
    }catch(e){show({error:e.message})}
  };
  input.onkeydown=e=>{if((e.ctrlKey||e.metaKey)&&e.key==="Enter"){e.preventDefault();run.click()}};
  if(description)prose(section,description,"note");
}
for(const p of pages){
  const group={"01":"Chapters",A:"Appendices",G1:"Function workshop",D1:"Projects"}[p.id];
  if(group)add(nav,"small",group);
  const a=add(nav,"a");a.href="#"+p.id;
  add(a,"span",p.id);a.append(p.heading.split(" · ")[1]);
  add(picker,"option",p.heading).value=p.id;
}
picker.onchange=()=>location.hash=picker.value;
function render(){
  for(const w of workers)w.terminate();
  workers.clear();main.replaceChildren();
  const p=pages.find(x=>x.id===(location.hash.slice(1)||notebook.last))||pages[0];
  notebook.visit(p.id);
  document.title=p.heading+" · Measure Lab";
  picker.value=p.id;
  for(const a of nav.querySelectorAll("a")){
    if(a.hash==="#"+p.id){a.setAttribute("aria-current","page");a.scrollIntoView({block:"nearest"})}
    else a.removeAttribute("aria-current");
  }
  const group=p.id.length===1?"Appendix":p.id.startsWith("G")?"Graph":p.id.startsWith("D")?"Project":"Chapter";
  add(main,"div","Calculator companion   /   "+group+" "+p.id,"tag");
  add(main,"h1",p.heading.split(" · ")[1]);
  prose(main,p.intro,"lead");
  const help=fold(main,"How to use the two calculators");
  prose(help,"Change an entry and press Run or ⌘/Ctrl + Enter. Each run starts fresh. Open My work to export your changes and notes. Only run code you trust.");
  prose(help,"RiX reads 1/3 exactly. A colon joins interval ends. Use nonnegative integer budgets and positive piece counts. A result of 1/1 can mean true and _ can mean false. RatCalc uses JavaScript. Keep exact arithmetic inside the R tag or use methods on exact values. A plain JavaScript division rounds.");
  prose(help,"Use G1–G4 for editable plots. The graph formula in RatCalc uses ^ for powers. Ordinary JavaScript uses **. In the construction area earlier definitions are loaded for you. The last expression is the one displayed.");
  const syntax=fold(main,"RiX syntax at hand");
  for(const [form,note] of [
    ["x := 3/2; x ~= 5/3;","Introduce a name, then replace its value."],
    ["F(x) -> x^2; F(3)","Use an uppercase name for a callable."],
    ["[1,2,3].Map(x->x^2)","Apply a rule to each item. List indices start at 1."],
    ["(x>0 && x<1) ?: :inside ?_ :outside","Choose a branch. Parenthesize the entire test."],
    ["{; t := 2; t^3 }","Blocks return their last expression. Use @ to reach an outer binding."],
    ["{@ j=1; j<=@n; {; @total += j; }; j+=1 }","Loop with a counter. Define n and total in the surrounding block."],
    ["{= width=1/10, maxCalls=8 }","Make a record. Use result[:status] to read a field."]
  ]){add(syntax,"code",form);prose(syntax,note)}
  for(const [engine,label] of [["rx","RiX"],["js","RatCalc · JavaScript"]])
    editor(main,label,engine,p[engine],p.id+engine,"",p[engine+"Note"]);
  if(p.rows.length){
    const rows=fold(main,"From the book · "+p.rows.length+" calculations");
    p.rows.forEach(({rx,js,want},i)=>{
      const row=fold(rows,rx+"   =   "+want);
      editor(row,"RiX","rx",rx,p.id+"r"+i);
      editor(row,"RatCalc","js",js,p.id+"j"+i);
    });
  }
  add(main,"h2","Build in plain RiX");prose(main,p.task);
  const prior=chapters.slice(0,p.through).map(c=>c.stage).join("\n")+"\n";
  const note=p.through?"Loaded through "+chapters[p.through-1].id+". Add your definitions and a test call below.":"Begin with your own definitions and a test call.";
  prose(main,note,"note");
  editor(main,"Your construction","rx","## Try your idea here\n",p.id+"try",prior);
  add(main,"h2","Investigate");prose(main,p.question,"question");
  const notes=add(main,"textarea");
  const noteKey=p.id+"notes";
  notes.rows=4;
  notes.setAttribute("aria-label","Notes for "+p.heading);
  notes.placeholder="My observations, questions and results…";
  notes.value=edits.get(noteKey)??"";
  notes.oninput=()=>notebook.change(noteKey,notes.value||null);
  const solution=fold(main,"Check your reasoning");
  prose(solution,p.resolution);
  if(p.stage){
    const query=p.stage.match(/^##\? (.+) => /m)?.[1]||"";
    editor(solution,"Canonical stage "+p.id,"rx",p.stage+"\n\n"+query,p.id+"answer",prior,"Change the last line to try any of the checks. Lines beginning with ## are comments.");
  }
  const next=pages[pages.indexOf(p)+1]||pages[0];
  add(main,"a",next.heading+"  →","next").href="#"+next.id;
  const credit=fold(main,"About this edition");
  prose(credit,"Taking the Measure of Real Numbers · 19 chapters, 4 appendices, 4 graph experiments and 8 projects. Calculations run in your browser using RiX Playground and RatCalc with the RatMath Shelf.");
  add(credit,"pre",licenses);
  window.scrollTo(0,0);
}
window.addEventListener("hashchange",render);
render();
