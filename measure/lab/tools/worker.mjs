import {compute} from "../build/runtime.mjs";
self.onmessage=({data:{engine,src}})=>{
  try{
    const {text,svg}=compute(engine,src);
    self.postMessage({text,svg});
  }catch(e){self.postMessage({error:e.message||String(e)})}
};
