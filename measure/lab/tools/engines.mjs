import {mkdirSync} from "node:fs";
const root=process.env.RAT;
if(!root)throw Error("Set RAT to the local RatMath workspace");
mkdirSync("build",{recursive:true});
const runtime=(await Bun.file("tools/runtime.mjs").text())
 .replace("rix-lab",root+"/rix-web/src/repl-runtime.js")
 .replace("ratcalc-lab",root+"/apps/calc/src/session.js")
 .replace("shelf-lab",root+"/shelf/ratmath/index.js");
await Bun.write("build/runtime.mjs",runtime);
export const {compute}=await import("../build/runtime.mjs");
