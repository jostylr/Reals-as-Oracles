import {createRixRepl} from "rix-lab";
import {createSession} from "ratcalc-lab";
import * as shelf from "shelf-lab";
export function compute(engine,src){
  const rx=engine==="rx";
  const session=rx?createRixRepl():createSession({shelf});
  if(rx)session.setNumberConfig({display:"/"});
  const result=rx?session.run(src):session.evaluate(src);
  if(rx?result.type==="error":!result.ok)throw Error(result.text||result.message||"Evaluation failed");
  const {text,value,html}=result;
  const svg=(rx?html:typeof value==="string"?value:"")?.match(/<svg\b[\s\S]*?<\/svg>/)?.[0];
  return {text:svg?"":text,svg,exact:String(value)};
}
