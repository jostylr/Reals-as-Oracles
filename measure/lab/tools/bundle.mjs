import "./engines.mjs";
const b=await Bun.build({entrypoints:["tools/worker.mjs"],target:"browser",format:"iife",minify:{whitespace:true,syntax:true,identifiers:false}});
if(!b.success){for(const x of b.logs.slice(0,6))console.error(x.message);throw Error("Worker build failed")}
await Bun.write("build/worker.js",b.outputs[0]);
