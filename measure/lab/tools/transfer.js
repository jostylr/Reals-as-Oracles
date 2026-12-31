const notebook=createNotebook(pages,()=>window.localStorage,message=>$("#save-state").textContent=message);
function download(ext,text,type){
  const link=document.createElement("a");
  const url=URL.createObjectURL(new Blob([text],{type}));
  link.href=url;
  link.download="Measure-Lab-"+new Date().toISOString().slice(0,10)+"."+ext;
  document.body.append(link);
  link.click();
  link.remove();
  setTimeout(()=>URL.revokeObjectURL(url),30000);
}
$("#backup").onclick=()=>download("json",notebook.backup(),"application/json");
$("#markdown").onclick=()=>download("md",notebook.markdown(),"text/markdown;charset=utf-8");
const fileInput=$("#restore-file");
$("#restore").onclick=()=>fileInput.click();
fileInput.onchange=async()=>{
  const file=fileInput.files[0];
  fileInput.value="";
  if(!file)return;
  try{
    const plan=notebook.review(await file.text());
    const message="Import "+plan.count+" cells and open the saved lesson? "+
      plan.conflicts+" differing local edits will be replaced. Other work stays in place. Only import trusted files.";
    if(!confirm(message))return;
    const id=plan.apply();
    if(location.hash==="#"+id)render();
    else location.hash=id;
  }catch(e){
    alert("Could not import this backup. "+e.message);
  }
};
