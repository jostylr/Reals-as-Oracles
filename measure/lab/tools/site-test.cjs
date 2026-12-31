// Run after bun tools/build.mjs --site. No server or browser is required.
const fs=require("node:fs"),path=require("node:path"),vm=require("node:vm"),assert=require("node:assert/strict");
const site=path.resolve("../../docs");
const read=f=>fs.readFileSync(path.join(site,f),"utf8");
const lab=read("measure-lab.html");
const pages=JSON.parse(lab.match(/id="material"[^>]*>(.*?)<\/script>/s)[1]).pages;
const essays=fs.readdirSync(path.join(site,"papers")).filter(f=>f.endsWith(".html"));
const hostedWorker=lab.match(/data-worker="([^"]+)"/)[1];
assert.equal(read(hostedWorker),fs.readFileSync("build/worker.js","utf8"));
const chapters=pages.filter(p=>p.stage);
assert.equal(essays.length,7);
const guide=read("book.html");
for(const {id,title} of chapters){
  assert.ok(guide.includes('id="ch'+id+'"') && guide.includes('href="measure-lab.html#'+id+'"') && guide.includes("<h3>"+title+"</h3>"),title);
}
for(const file of essays){
  const article=read("papers/"+file);
  const slug=file.slice(0,-5);
  assert.ok(read("index.html").includes("papers/"+file));
  assert.ok(article.includes("/releases/latest/download/"+slug+".pdf"));
  assert.ok(article.includes("/blob/main/papers/"+slug+".tex"));
}
for(const file of ["index.html","book.html","measure-lab.html",...essays.map(x=>"papers/"+x)]){
  const html=read(file);
  for(const [,href] of html.matchAll(/\b(?:href|src)="([^"]+)"/g)){
    if(href.startsWith("https://"))continue;
    const [url,id]=href.split("#");
    const dest=url?path.join(path.dirname(file),url):file;
    assert.ok(fs.existsSync(path.join(site,dest)),file+" → "+href);
    if(id)assert.ok(dest==="measure-lab.html"?pages.some(p=>p.id===id):read(dest).includes('id="'+id+'"'),href);
  }
}
const controls={};
const document={getElementById:id=>(controls[id]??={setAttribute(){}})};
vm.runInNewContext(read("assets/ruler.js"),{document});
const rational=s=>{const [a,b=1]=s.split("/");return a/b};
for(let i=0;i<=12;i++){
  const l=rational(controls.lhs.textContent),r=rational(controls.rhs.textContent);
  assert.ok(l*l<2 && r*r>2 && r-l===2**-i);
  assert.equal(rational(controls.mid.textContent),(l+r)/2);
  controls.halve.onclick();
}
assert.equal(controls.halve.disabled,true);
controls.back.onclick();
assert.equal(controls.step.textContent,"Width 1/2048");
controls.restart.onclick();
assert.equal(controls.lhs.textContent,"1");
assert.equal(controls.rhs.textContent,"2");
console.log(essays.length+" essays, "+chapters.length+" chapter links, local assets, worker parity and ruler checked.");
