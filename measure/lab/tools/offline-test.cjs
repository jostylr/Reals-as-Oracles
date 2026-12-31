// Run with Node. Exercise the actual embedded worker without Node globals.
const vm=require("node:vm"),fs=require("node:fs"),assert=require("node:assert/strict");
const html=fs.readFileSync("build/Measure-Lab.html","utf8");
const extract=id=>html.split('<script id="'+id+'"')[1].split("</script>")[0].split(">").slice(1).join(">");
const {pages}=JSON.parse(extract("material"));
const script=new vm.Script(Buffer.from(extract("engine"),"base64").toString());
const stages=pages.filter(p=>p.stage);
let count=0,plots=0;
function evaluate(engine,src){
  let result;
  const ctx={console,Blob,TextDecoder,TextEncoder,URL,URLSearchParams,performance,setTimeout,clearTimeout,structuredClone,crypto:globalThis.crypto,atob,btoa,postMessage:msg=>result=msg};
  ctx.self=ctx;
  script.runInNewContext(ctx);
  ctx.onmessage({data:{engine,src}});
  assert.ok(!result.error,result.error);
  if(result.svg){
    assert.ok(!/undefined|NaN/.test(result.svg));
    plots++;
  }else assert.ok(result.text && result.text!=="_","Empty answer");
  count++;
  return result.text;
}
for(const page of pages){
  console.log(page.heading);
  for(const engine of ["rx","js"])evaluate(engine,page[engine]);
  if(page.stage){
    const [,call,want]=page.stage.match(/^##\? (.+) => (.+)$/m);
    const code=stages.slice(0,page.through+1).map(c=>c.stage).join("\n");
    assert.equal(evaluate("rx",code+"\n"+call),want);
  }
}
assert.equal(plots,11);
console.log(count+" embedded runs, "+plots+" plots");
