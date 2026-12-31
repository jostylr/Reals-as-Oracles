// Exercise the save and export code as delivered in the site.
const assert=require("node:assert/strict");
const fs=require("node:fs"),vm=require("node:vm");
const root="../../docs/";
const html=fs.readFileSync(root+"measure-lab.html","utf8");
const {pages}=JSON.parse(html.match(/id="material"[^>]*>(.*?)<\/script>/s)[1]);
const js=fs.readFileSync(root+"assets/lab.js","utf8");
const create=vm.runInNewContext(js.split('const $=sel')[0]+"\ncreateNotebook");
const data=new Map();
let state;
const storage={
  getItem:key=>data.get(key)??null,
  setItem:(key,val)=>data.set(key,val),
  removeItem:key=>data.delete(key)
};
const open=(s=storage)=>create(pages,()=>s,m=>state=m);
let a=open();
a.visit("18");
a.change("18try","PicardIterate(1,4)");
a.change("18notes","The upper edge moved\n```rix\n1+2");
a.change("18j0","R`1/3`");
a.change("18rx","");
let b=open();
assert.equal(b.last,"18");
assert.equal(b.edits.get("18rx"),"");
assert.equal(b.edits.size,4);
const md=b.markdown();
assert.match(md,/```rix singleton/);
assert.match(md,/Center\(i\) ->/);
assert.match(md,/````text\nThe upper edge/);
assert.match(md,/```js\nR`1\/3`/);
const copy=b.backup();
b.change("18rx",null);
assert.equal(open().edits.size,3);
b.change("18try","newer");
b.change("G1notes","unrelated");
const plan=b.review(copy);
assert.equal(plan.conflicts,1);
assert.equal(b.edits.get("18try"),"newer");
assert.equal(plan.apply(),"18");
assert.equal(open().edits.get("18try"),"PicardIterate(1,4)");
assert.equal(open().edits.get("G1notes"),"unrelated");
for(const invalid of ["{","null",JSON.stringify({...JSON.parse(copy),version:2}),
  JSON.stringify({...JSON.parse(copy),edits:{unknown:"x"}}),
  JSON.stringify({...JSON.parse(copy),edits:{"18try":[]}})])
  assert.throws(()=>b.review(invalid));
assert.equal(open().edits.size,5);
const limited=open({...storage,setItem(){throw Error("quota")}});
limited.change("18try","unsaved");
assert.match(state,/Export a backup/);
assert.equal(JSON.parse(limited.backup()).edits["18try"],"unsaved");
const blocked=create(pages,()=>{throw Error("disabled")},s=>state=s);
blocked.visit("G1");
blocked.change("G1notes","in memory");
assert.match(state,/Export a backup/);
assert.match(blocked.markdown(),/in memory/);
console.log("Passed reload, reset, exports, merge, validation and storage failures.");
