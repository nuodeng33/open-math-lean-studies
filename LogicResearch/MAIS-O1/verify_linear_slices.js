// Finite replay of linear substring extraction and fixed-width numeral contexts.
function replay() {
  // A self-contained finite test of the raw-string slice algorithm.
  // This does not verify PA metatheorems.
  let state=20261211>>>0;
  const rnd=n=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state%n;};
  const idCost=i=>2+2*Math.floor(Math.log2(i+1));
  const cost=row=>row.reduce((n,x)=>n+(typeof x==="string"?x.length:idCost(x)),0);
  function lengths(defs) {
    const L=[];
    for(const row of defs)L.push(row.reduce((s,x)=>s+(typeof x==="string"?BigInt(x.length):L[x]),0n));
    return L;
  }
  function length(row,L){return row.reduce((s,x)=>s+(typeof x==="string"?BigInt(x.length):L[x]),0n);}
  function expand(row,defs){return row.map(x=>typeof x==="string"?x:expand(defs[x],defs)).join("");}
  function extract(row,a,b,defs,L) {
    const out=[];let p=0n;
    for(const x of row){
      const q=p+(typeof x==="string"?BigInt(x.length):L[x]);
      const l=a>p?a:p,r=b<q?b:q;
      if(l<r){
        if(l===p&&r===q)out.push(x);
        else if(typeof x==="string")out.push(x.slice(Number(l-p),Number(r-p)));
        else out.push(...extract(defs[x],l-p,r-p,defs,L));
      }
      p=q;
    }
    return out;
  }
  let slices=0,maxCostRatio=0,contexts=0,maxContextRatio=0;
  for(let z=0;z<500;z++){
    const defs=[];
    for(let i=0;i<1+rnd(9);i++){
      const row=[];
      for(let j=0;j<1+rnd(6);j++)row.push(i&&rnd(3)!==0?rnd(i):["a","bc","def","gh",""][rnd(5)]);
      defs.push(row);
    }
    const root=[rnd(defs.length),"ab",rnd(defs.length)],L=lengths(defs),word=expand(root,defs);
    const total=defs.reduce((s,r)=>s+cost(r),cost(root));
    for(let i=0;i<50;i++){
      let a=rnd(word.length+1),b=rnd(word.length+1);if(a>b)[a,b]=[b,a];
      const res=extract(root,BigInt(a),BigInt(b),defs,L);
      if(expand(res,defs)!==word.slice(a,b)||cost(res)>2*total)throw Error("slice mismatch");
      maxCostRatio=Math.max(maxCostRatio,cost(res)/total);slices++;
    }
    // Fixed-width bit-block mapping and literal one-hole context composition.
    const bits=s=>[...s].map(c=>(c.charCodeAt(0)-97).toString(2).padStart(3,"0")).join("");
    const pre={"0":"(* 2 ","1":"(+ (* 2 "},post={"0":")","1":") 1)"};
    const transformed=[];
    const process=(row,flip)=>{
      const items=flip?[...row].reverse():row;
      return items.flatMap(x=>{
        if(typeof x==="number")return [2*x+(flip?0:1)];
        const bs=[...bits(x)];
        if(flip)bs.reverse();
        return [bs.map(b=>flip?pre[b]:post[b]).join("")];
      });
    };
    for(const row of defs)transformed.push(process(row,true),process(row,false));
    const P=process(root,true),S=process(root,false);
    // The leading marker bit is innermost because Horner processes MSB first.
    const output=[...P,pre["1"],"0",post["1"],...S];
    const actual=expand(output,transformed);
    let expected="0";
    for(const bit of "1"+bits(word))expected=pre[bit]+expected+post[bit];
    if(actual!==expected)throw Error("context mismatch");
    const newCost=transformed.reduce((s,r)=>s+cost(r),cost(output));
    if(newCost>100*(total+1))throw Error("linear charge mismatch");
    maxContextRatio=Math.max(maxContextRatio,newCost/(total+1));contexts++;
  }
  const defs=[["ab"]];
  for(let i=1;i<=256;i++)defs.push([i-1,i-1]);
  const L=lengths(defs),root=[256],total=L[256],a=(1n<<200n)+1n,b=total-(1n<<180n)+1n;
  const result=extract(root,a,b,defs,L);
  if(length(result,L)!==b-a)throw Error("huge slice length");
  // Exact periodic-language check: each rule is a concatenation of even-length
  // copies of "ab"; a slice is periodic iff each copied item has correct phase.
  let phase=Number(a%2n);
  for(const x of result){
    if(typeof x==="number"){
      if(phase!==0||L[x]%2n!==0n)throw Error("huge slice phase");
    }else{
      for(const c of x){if(c!=="ab"[phase])throw Error("huge literal");phase^=1;}
    }
  }
  const K=defs.reduce((s,r)=>s+cost(r),cost(root));
  if(cost(result)>2*K)throw Error("huge slice charge");
  return {sliceChecks:slices,grammars:500,maxObservedSliceChargeRatio:maxCostRatio,bitBlockContextChecks:contexts,maxObservedContextChargeRatio:maxContextRatio,hugeWordLength:total.toString(),hugeSliceLength:(b-a).toString(),hugeSliceCharge:cost(result),rawGrammarCharge:K,scope:"Exact finite string/length checks; abstract context syntax, not a PA proof checker."};
}
console.log(JSON.stringify(replay(),null,2));
