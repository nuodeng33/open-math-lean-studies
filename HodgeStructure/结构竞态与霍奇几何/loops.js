// Exact small instances for note 10. Run node loops.js.
// Also used for the interactive instructions in the local reader.
(function(scope){
"use strict";
const range=n=>Array.from({length:n},(_,i)=>i);
function pc(m){let n=0;while(m){n++;m&=m-1}return n}
function annihilators(r,V){
  return range(1<<r).filter(h=>h>0&&V.every(v=>!(pc(h&v)&1)));
}
function span(V){
  const S=new Set([0]);
  for(const v of V)for(let w of [...S])S.add(v^w);
  return [...S].sort((a,b)=>a-b);
}
function partition(r,h){
  let n=1<<r;
  let left=[],right=[];
  for(let i=0;i<n;i++) (pc(i&h)&1?right:left).push(i.toString(2).padStart(r,"0"));
  return [left.concat(["P₀","P₁"]),right.concat(["Q₀","Q₁"])];
}
function check(ok){if(!ok)throw Error("finite check failed")}
function trial(r){
  const m=1<<r,n=m+4,k=n/2,mask=(1<<n)-1,all=range(m);
  const maps=all.map(v=>range(n).map(i=>i<m?i^v:i<m+2?i^(v&1):i^((v>>1)&1)));
  const counts=new Map();let full=n,bal=0;
  // Keep first coordinate in the first block to remove the unordered swap.
  for(let S=1;S<mask;S+=2){
    let a=pc(S),cost=Math.max(a,n-a),z=0;
    if(cost>m)continue;
    for(const v of all){
       let perm=0;
       for(let t=S;t;t&=t-1)perm |= 1<<maps[v][31-Math.clz32(t&(-t))];
       if(perm===S||perm===(mask^S))z |= 1<<v;
       else if(cost!==k)break;
    }
    if(z===(1<<m)-1)full=Math.min(full,cost);
    if(cost===k){bal++;counts.set(z,(counts.get(z)||0)+1)}
  }
  check(full===m);
  const max=[...counts.keys()].filter(x=>![...counts.keys()].some(y=>x!==y&&!(x&~y)));
  const hyper=all.slice(1).map(h=>all.reduce((s,i)=>s|((pc(i&h)&1)?0:1<<i),0));
  check(max.length===hyper.length&&max.every(z=>hyper.includes(z)));
  console.log("r",r,"balanced partitions",bal,"minimal full cost",full,
              "different stabilizers",counts.size,"maximal stabilizers",max.length);
  let S=new Set([1]),hist=[0];
  for(let i=0;i<=r;i++){
    let tests=[...S].filter(x=>pc(x)===(1<<i));
    let hits=tests.map(z=>max.reduce((s,x,j)=>s|((z&~x)===0?1<<j:0),0));
    let best=Infinity;
    for(let menu=1;menu<1<<max.length;menu++)if(pc(menu)<best&&hits.every(h=>menu&h))best=pc(menu);
    check(best===(i===r?Infinity:(1<<(i+1))-1));
    hist[i]=best;
    let more=new Set(S);
    for(let z of tests)for(let j of all)if(!(z>>j&1)){
      let out=z;for(let i of all)if(z>>i&1)out|=1<<(i^j);
      more.add(out)
    }
    S=more;
  }
  console.log("menus from zero through",r,"loops:",hist);
}
const api={annihilators,span,partition,trial};
if(typeof module!=="undefined"&&module.exports){
 module.exports=api;
 if(require.main===module){trial(3);trial(4);console.log("PASS: exhaustive support partitions, stabilizers and menus.")}
}else scope.LoopTest=api;
})(globalThis);
