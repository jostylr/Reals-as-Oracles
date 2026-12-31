// All comparisons use integers. Only the artwork uses screen coordinates.
const get=id=>document.getElementById(id);
const historyOfCuts=[[1,2,1]];
const fraction=(a,b)=>{while(b>1 && a%2===0){a/=2;b/=2}return b===1?String(a):a+"/"+b};
function draw(){
  const [a,b,d]=historyOfCuts.at(-1);
  const m=a+b, q=2*d;
  const x=n=>28+384*(n/d-1);
  get("span").setAttribute("x",x(a));
  get("span").setAttribute("width",Math.max(1,x(b)-x(a)));
  get("pointer").setAttribute("x1",x(m/2));
  get("pointer").setAttribute("x2",x(m/2));
  get("lhs").textContent=fraction(a,d);
  get("rhs").textContent=fraction(b,d);
  get("mid").textContent=fraction(m,q);
  get("step").textContent="Width 1"+(d===1?"":"/"+d);
  const left=m*m>2*q*q;
  get("decision").textContent=d===4096?
    "Twelve cuts leave a gap of 1/4096. Every decision used integers. Try the lab for a different root.":
    "The midpoint is "+fraction(m,q)+". Its square is "+(left?"above":"below")+" 2 because "+m*m+(left?" > ":" < ")+2*q*q+". Keep the "+(left?"left":"right")+" half.";
  get("halve").disabled=d===4096;
  get("back").disabled=d===1;
}
get("halve").onclick=()=>{
  const [a,b,d]=historyOfCuts.at(-1);
  if(d>=4096)return;
  const m=a+b;
  historyOfCuts.push(m*m>8*d*d?[2*a,m,2*d]:[m,2*b,2*d]);
  draw();
};
get("back").onclick=()=>{if(historyOfCuts.length>1)historyOfCuts.pop();draw()};
get("restart").onclick=()=>{historyOfCuts.length=1;draw()};
draw();
