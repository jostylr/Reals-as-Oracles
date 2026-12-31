import {readFileSync,readdirSync,mkdirSync,writeFileSync} from "node:fs";
const files=readdirSync("stages").filter(f=>f.endsWith(".rix")).sort();
const last=process.argv[2]??"D";
const end=files.indexOf(last+".rix");
if(end<0) throw Error("Choose 01 through 19 or A through D");
const source=files.slice(0,end+1).map(f=>"## Stage "+f+"\n"+readFileSync("stages/"+f,"utf8").replace(/^##\?.*\n/gm,"")).join("\n");
const exports=[...source.matchAll(/^([A-Z]\w+)\(([^)]*)\) ->/gm)];
const names=exports.map(([,name])=>name);
const methods=exports.map(([,name,args])=>"  "+name+"=(self,"+args+")->"+name+"("+args+")");
const plugin=`/**
id: measure
description: Taking the Measure through stage ${last}
kind: rix
mount: measure
exports: [${names.join(", ")}]
groups: [Exact]
permissions: []
**/
${source}
measureNamespace = (i) -> Center(i);
measureNamespace._proto = {=
${methods.join(",\n")}
};
.Host.RegisterCallableValue("measure",measureNamespace,"Interval lab",["Exact"]);
`;
mkdirSync("build/plugins",{recursive:true});
writeFileSync("build/measure.rix",source);
writeFileSync("build/plugins/measure.plugin.rix",plugin);
writeFileSync("build/demo.rix",".measure.Center(2:5);\n");
console.log(names.length+" functions through "+last);
