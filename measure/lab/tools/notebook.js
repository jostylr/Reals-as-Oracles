// Shared by the standalone file and the static site. One key per cell keeps
// work in unrelated chapters independent when several tabs are open.
function createNotebook(pages,getStorage,report){
  const namespace="reals-as-oracles:measure:v1:";
  const format="taking-the-measure";
  const cells=new Map(), edits=new Map(), dirty=new Set();
  const chapters=pages.filter(p=>p.stage);
  for(const p of pages){
    const register=(suffix,label,lang,prior=false)=>cells.set(p.id+suffix,{p,label,lang,prior});
    register("rx","RiX","rix singleton");
    register("js","RatCalc","js");
    p.rows.forEach((row,i)=>{
      register("r"+i,"Example "+(i+1)+" · RiX","rix singleton");
      register("j"+i,"Example "+(i+1)+" · RatCalc","js");
    });
    register("try","My construction","rix singleton",true);
    register("notes","Notes","text");
    if(p.stage)register("answer","Edited solution","rix singleton",true);
  }
  const warning="Browser storage unavailable or full. Export a backup before leaving.";
  let storage,last;
  try{
    storage=getStorage();
    for(const key of cells.keys()){
      const value=storage.getItem(namespace+key);
      if(value!==null)edits.set(key,value);
    }
    last=storage.getItem(namespace+"last");
    report(edits.size?"Restored work from this browser":"Autosave on this browser");
  }catch{report(warning)}
  function flush(){
    try{
      for(const key of dirty){
        if(edits.has(key))storage.setItem(namespace+key,edits.get(key));
        else storage.removeItem(namespace+key);
        dirty.delete(key);
      }
      report("Saved on this browser");
    }catch{report(warning)}
  }
  function change(key,value){
    if(!cells.has(key))throw Error("Unknown cell");
    if(value===null)edits.delete(key);
    else edits.set(key,value);
    dirty.add(key);
    flush();
  }
  function visit(id){
    last=id;
    try{storage.setItem(namespace+"last",id)}catch{report(warning)}
  }
  function backup(){
    return JSON.stringify({format,version:1,lesson:last,edits:Object.fromEntries(edits)},null,2);
  }
  function review(text){
    const obj=JSON.parse(text);
    if(obj?.format!==format || obj.version!==1 || !pages.some(p=>p.id===obj.lesson)
      || !obj.edits || typeof obj.edits!=="object" || Array.isArray(obj.edits))
      throw Error("Choose a version 1 Measure Lab backup.");
    const pairs=Object.entries(obj.edits);
    let conflicts=0;
    for(const [key,value] of pairs){
      if(!cells.has(key)||typeof value!=="string")throw Error("Unrecognized exercise or invalid text.");
      if(edits.has(key)&&edits.get(key)!==value)conflicts++;
    }
    return {count:pairs.length,conflicts,apply(){
      for(const [key,value] of pairs){edits.set(key,value);dirty.add(key)}
      visit(obj.lesson);
      flush();
      return last;
    }};
  }
  function markdown(){
    const lines=["# Taking the Measure · My workbook","","RiX blocks run independently. Review code before opening in a live notebook. JavaScript blocks use RatCalc.",""];
    let current;
    for(const [key,{p,label,lang,prior}] of cells){
      if(!edits.has(key))continue;
      if(p!==current){lines.push("## "+p.heading,"");current=p}
      const prefix=prior?chapters.slice(0,p.through).map(c=>c.stage+"\n").join(""):"";
      const code=prefix+edits.get(key);
      const fence="`".repeat(Math.max(3,...Array.from(code.matchAll(/`+/g),m=>m[0].length+1)));
      lines.push("### "+label,"",fence+lang,code,fence,"");
    }
    if(!current)lines.push("No edits yet.");
    return lines.join("\n");
  }
  return {edits,change,visit,backup,review,markdown,get last(){return last}};
}
