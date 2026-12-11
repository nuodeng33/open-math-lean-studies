// Exact finite replay of compressed parser recurrences; not an Enderton proof checker.
function replay(){
  let state=421113;const rnd=n=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state%n};
  const leaf=s=>({s,n:1n}),cat=(a,b)=>!a?b:!b?a:{a,b,n:a.n+b.n};
  function slice(w,l,r){if(!w||r<=l)return null;if(l===0n&&r===w.n)return w;if(w.s!==undefined)throw Error("nonintegral leaf");return cat(slice(w.a,l<w.a.n?l:w.a.n,r<w.a.n?r:w.a.n),slice(w.b,l>w.a.n?l-w.a.n:0n,r>w.a.n?r-w.a.n:0n))}
  const get=(w,i)=>w.s!==undefined?w.s:i<w.a.n?get(w.a,i):get(w.b,i-w.a.n);
  const str=w=>w? w.s!==undefined?[w.s]:[...str(w.a),...str(w.b)]:[];
  const len=w=>w?.n??0n;
  function first(w,p,memo=new Map()){if(!w)return null;if(memo.has(w))return memo.get(w);let x;if(w.s!==undefined)x=p(w.s)?0n:null;else{const a=first(w.a,p,memo);const b=a===null?first(w.b,p,memo):null;x=a!==null?a:b===null?null:w.a.n+b;}memo.set(w,x);return x}
  const open=s=>s.startsWith("O:"),close=s=>s==="C",marked=s=>s==="O:q:x";
  function annotate(w,memo=new Map()){
    if(memo.has(w))return memo.get(w);let v;
    if(w.s!==undefined)v={w,l:close(w.s)?1n:0n,r:open(w.s)?1n:0n,os:open(w.s)?leaf(w.s):null};
    else{let a=annotate(w.a,memo),b=annotate(w.b,memo),j=a.r<b.l?a.r:b.l;v={w,a,b,j,l:a.l+b.l-j,r:a.r+b.r-j,os:cat(slice(a.os,0n,a.r-j),b.os)};}
    memo.set(w,v);return v;
  }
  function origO(v,i){if(v.w.s!==undefined)return 0n;return i<v.a.r-v.j?origO(v.a,i):v.a.w.n+origO(v.b,i-(v.a.r-v.j))}
  function origC(v,i){if(v.w.s!==undefined)return 0n;return i<v.a.l?origC(v.a,i):v.a.w.n+origC(v.b,i-v.a.l+v.j)}
  function crossing(v){if(!v.a||v.j===0n)return null;let lo=v.a.r-v.j;let z=first(slice(v.a.os,lo,v.a.r),marked);if(z===null)return null;let i=lo+z;return [origO(v.a,i),v.a.w.n+origC(v.b,v.a.r-i-1n)+1n]}
  function direct(a){let stack=[],cl=[],pairs=[];for(let i=0;i<a.length;i++){if(open(a[i]))stack.push(i);else if(close(a[i])){if(stack.length)pairs.push([stack.pop(),i+1]);else cl.push(i)}}return {stack,cl,pairs}}
  function build(a){if(a.length===1)return leaf(a[0]);let j=1+rnd(a.length-1);return cat(build(a.slice(0,j)),build(a.slice(j)))}
  const alphabet=["O:q:x","O:q:y","O:f","C","x","y","0"];
  let checks=0,collapseChecks=0;
  function inspect(v){
    let a=str(v.w),d=direct(a);if(v.r!==BigInt(d.stack.length)||v.l!==BigInt(d.cl.length)||JSON.stringify(str(v.os))!==JSON.stringify(d.stack.map(i=>a[i])))throw Error("summary");
    d.stack.forEach((p,i)=>{if(origO(v,BigInt(i))!==BigInt(p))throw Error("open select")});
    d.cl.forEach((p,i)=>{if(origC(v,BigInt(i))!==BigInt(p))throw Error("close select")});
    if(v.a){let c=Number(v.a.w.n),sp=d.pairs.filter(([i,j])=>i<c&&c<j&&marked(a[i])).sort((x,y)=>x[0]-y[0]);let x=crossing(v);if(sp.length?(!x||x[0]!==BigInt(sp[0][0])||x[1]!==BigInt(sp[0][1])):x!==null)throw Error("crossing");inspect(v.a);inspect(v.b)}
    checks++;
  }
  // Include arbitrary incomplete fragments; independently verify each node.
  for(let i=0;i<600;i++){let a=Array.from({length:1+rnd(45)},()=>alphabet[rnd(alphabet.length)]);inspect(annotate(build(a)))}
  function reduceMarked(v){
    let a=str(v.w);
    if(!v.a)return a.map(x=>({raw:x,weight:1}));
    let r=[...reduceMarked(v.a),...reduceMarked(v.b)],hit=crossing(v);
    if(hit){let l=Number(hit[0]),h=Number(hit[1]),p=0,pre=[],post=[];for(let x of r){let q=p+x.weight;if(q<=l)pre.push(x);else if(p>=h)post.push(x);else if(p<l||q>h)throw Error("crossing bisected marker");p=q}r=[...pre,{raw:"M:"+a.slice(l,h).join("/"),weight:h-l},...post]}
    let directOut=[],d=direct(a),ps=d.pairs.filter(([i])=>marked(a[i])).sort((x,y)=>x[0]-y[0]);let i=0;
    while(i<a.length){let pair=ps.find(x=>x[0]===i);if(pair){directOut.push({raw:"M:"+a.slice(i,pair[1]).join("/"),weight:pair[1]-i});i=pair[1]}else directOut.push({raw:a[i++],weight:1})}
    if(JSON.stringify(r)!==JSON.stringify(directOut))throw Error("marked fold");collapseChecks++;return r;
  }
  for(let i=0;i<350;i++){let a=Array.from({length:1+rnd(36)},()=>alphabet[rnd(alphabet.length)]);reduceMarked(annotate(build(a)))}
  // General prefix-replacement stack summaries, tested independently by direct simulation.
  const syms=["F","T",")"];
  const eq=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
  const compose=(a,b)=>{
    if(!a||!b)return null;
    let n=Math.min(a.q.length,b.p.length);
    if(!eq(a.q.slice(0,n),b.p.slice(0,n)))return null;
    return a.q.length>=b.p.length?{p:a.p,q:[...b.q,...a.q.slice(n)]}:{p:[...a.p,...b.p.slice(n)],q:b.q};
  };
  const operations=[{p:["F"],q:["F","F",")"]},{p:["F"],q:["F",")"]},{p:["F"],q:["T","T",")"]},{p:["T"],q:["T","T",")"]},{p:["T"],q:[]},{p:[")"],q:[]}];
  function apply(op,s){if(!op||s.length<op.p.length||!eq(op.p,s.slice(0,op.p.length)))return null;return [...op.q,...s.slice(op.p.length)]}
  let stackChecks=0;
  for(let i=0;i<1000;i++){let a=Array.from({length:1+rnd(20)},()=>operations[rnd(operations.length)]);let sum=a.reduce(compose,{p:[],q:[]});let candidates=[[],...Array.from({length:16},()=>Array.from({length:rnd(22)},()=>syms[rnd(3)]))];if(sum)candidates.push(sum.p,[...sum.p,"F","T",")"]);for(let s of candidates){let d=s;for(let op of a)d=d===null?null:apply(op,d);let e=apply(sum,s);if(JSON.stringify(d)!==JSON.stringify(e))throw Error("stack composition");stackChecks++}}
  // A huge complete crossing tree with a marked opening near the middle.
  let X=leaf("O:q:y"),Z=leaf("C");
  for(let i=0;i<180;i++){X=cat(X,X);Z=cat(Z,Z)}
  let left=cat(cat(X,leaf("O:q:x")),X),right=cat(cat(Z,leaf("C")),Z),root=cat(left,right),v=annotate(root),hit=crossing(v),n=1n<<180n;
  if(!hit||hit[0]!==n||hit[1]!==3n*n+2n||v.l!==0n||v.r!==0n)throw Error("huge marked crossing");
  // Fixed-assignment caterpillar evaluation: compare the first mismatch
  // with direct composition of unary maps for NOT, implication, AND and OR.
  let boolChecks=0;
  const types=["N","LI","RI","LA","RA","LO","RO"];
  function evalMap(t,a,x){if(t==="N")return 1-x;if(t==="LI")return Number(!x||a);if(t==="RI")return Number(!a||x);if(t.endsWith("A"))return x&a;return x|a}
  const exp=t=>t==="LI"?0:t==="RI"?1:t.endsWith("A")?1:0;
  for(let i=0;i<10000;i++){let ops=Array.from({length:1+rnd(55)},()=>({t:types[rnd(types.length)],a:rnd(2)})),bottom=rnd(2),v=bottom;for(let j=ops.length-1;j>=0;j--)v=evalMap(ops[j].t,ops[j].a,v);
    let left=[],right=[],par=0,firstAbs=null;
    for(let j=0;j<ops.length;j++){let {t,a}=ops[j];if(t==="N")continue;if(t[0]==="L")left.push({j,t,a});else right.push({j,t,a})}
    let lm=left.find(o=>o.a!==exp(o.t)),rm=right.find(o=>o.a!==exp(o.t));
    firstAbs=lm&&rm?(lm.j<rm.j?lm:rm):lm||rm;
    let upto=firstAbs?firstAbs.j:ops.length;
    for(let j=0;j<upto;j++)par^=Number(ops[j].t==="N"||ops[j].t==="LI");
    let y=(firstAbs?evalMap(firstAbs.t,firstAbs.a,0):bottom)^par;
    if(v!==y)throw Error("caterpillar");boolChecks++;
  }
  return {bracketSummaryChecks:checks,collapseChecks,stackChecks,booleanChecks:boolChecks,hugeLength:root.n.toString(),hugeMarkedStart:hit[0].toString(),hugeMarkedEnd:hit[1].toString(),scope:"Finite replay of structural recurrences and one non-expanded BigInt case; no full compressed equality or arithmetic proof checker."}
}
console.log(JSON.stringify(replay(),null,2));
