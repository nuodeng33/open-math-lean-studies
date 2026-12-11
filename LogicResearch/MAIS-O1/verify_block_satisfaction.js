// Finite structural replay for the O1 linear-budget finite reflection note.
function replay() {
  // Finite structural replay only. No claim to verify PA or proof lengths.
  let state=0x4ae96f13;
  const rnd=n=>{state^=state<<13;state^=state>>>17;state^=state<<5;return (state>>>0)%n};
  const dom=[0,1,2], names=["x","y","z"];
  const mk=(depth)=>{
    if(depth===0||rnd(5)===0){
      const tm=()=>rnd(2)?names[rnd(3)]:rnd(3);
      return {k:"eq",a:tm(),b:tm()};
    }
    const k=["not","imp","and","or","all","ex"][rnd(6)];
    return k==="not"?{k,p:mk(depth-1)}:
      k==="all"||k==="ex"?{k,x:names[rnd(3)],p:mk(depth-1)}:
      {k,p:mk(depth-1),q:mk(depth-1)};
  };
  const isQ=f=>f.k==="all"||f.k==="ex";
  const read=(t,a)=>typeof t==="number"?t:a[t]??0;
  function direct(f,a){
    if(f.k==="eq")return read(f.a,a)===read(f.b,a);
    if(f.k==="not")return !direct(f.p,a);
    if(f.k==="imp")return !direct(f.p,a)||direct(f.q,a);
    if(f.k==="and")return direct(f.p,a)&&direct(f.q,a);
    if(f.k==="or")return direct(f.p,a)||direct(f.q,a);
    if(f.k==="all")return dom.every(v=>direct(f.p,{...a,[f.x]:v}));
    if(f.k==="ex")return dom.some(v=>direct(f.p,{...a,[f.x]:v}));
    throw Error("bad formula");
  }
  function block(f){
    let k=f.k,xs=[],p=f;
    while(p.k===k){xs.push(p.x);p=p.p;}
    return {k,xs,p};
  }
  function depth(f){
    if(f.k==="eq")return 0;
    if(isQ(f))return 1+depth(block(f).p);
    return Math.max(depth(f.p),f.q?depth(f.q):0);
  }
  function skeleton(f,leaves){
    if(f.k==="eq"||isQ(f)){let j=leaves.length;leaves.push(f);return {k:"leaf",j}}
    return {k:f.k,p:skeleton(f.p,leaves),...(f.q?{q:skeleton(f.q,leaves)}:{})};
  }
  function bool(f,bits){
    if(f.k==="leaf")return bits[f.j];
    if(f.k==="not")return !bool(f.p,bits);
    if(f.k==="imp")return !bool(f.p,bits)||bool(f.q,bits);
    if(f.k==="and")return bool(f.p,bits)&&bool(f.q,bits);
    if(f.k==="or")return bool(f.p,bits)||bool(f.q,bits);
    throw Error("bad skeleton");
  }
  function sat(f,a,d){
    if(depth(f)>d)throw Error("depth guard");
    let leaves=[],tree=skeleton(f,leaves),bits=[];
    for(const g of leaves){
      if(g.k==="eq"){bits.push(read(g.a,a)===read(g.b,a));continue}
      if(d<=0)throw Error("bad base");
      const {k,xs,p}=block(g);
      function tuple(i,as){
        if(i===xs.length)return sat(p,as,d-1);
        let a=dom.map(v=>tuple(i+1,{...as,[xs[i]]:v}));
        return k==="all"?a.every(Boolean):a.some(Boolean);
      }
      bits.push(tuple(0,a));
    }
    return bool(tree,bits);
  }
  let formulas=0,evaluations=0,coherence=0,quantifierClauses=0,repeatedBinderCases=0;
  for(let i=0;i<500;i++){
    let f=mk(5);
    if(i%5===0){
      let k=i%2===0?"all":"ex",x=names[rnd(3)];
      f={k,x,p:{k,x,p:f}};repeatedBinderCases++;
    }
    const d=depth(f);
    for(let x of dom)for(let y of dom){
      const a={x,y,z:rnd(3)},v=direct(f,a);
      if(sat(f,a,d)!==v)throw Error("block evaluation");
      evaluations++;
      if(sat(f,a,d+1)!==sat(f,a,d))throw Error("coherence");
      coherence++;
      if(isQ(f)){
        const bs=dom.map(w=>sat(f.p,{...a,[f.x]:w},d));
        if(sat(f,a,d)!==(f.k==="all"?bs.every(Boolean):bs.some(Boolean)))throw Error("Tarski quantifier clause");
        quantifierClauses++;
      }
    }
    formulas++;
  }
  // Duplicate elimination on a small propositional Hilbert MP fragment.
  const imp=(a,b)=>"("+a+">"+b+")";
  function normalize(lines,target){
    const seen=new Map(),out=[];
    for(let i=0;i<lines.length;i++){
      const line=lines[i];
      if(!seen.has(line.f)){
        const j=out.length;
        out.push(line.k==="ax"?line:{...line,p:seen.get(lines[line.p].f),q:seen.get(lines[line.q].f)});
        seen.set(line.f,j);
      }
      if(line.f===target)return out;
    }
    throw Error("missing target");
  }
  function check(lines){
    for(let j=0;j<lines.length;j++){
      const v=lines[j];
      if(v.k==="ax"){if(v.f!==imp(v.a,imp(v.b,v.a))&&v.f!==imp(v.a,v.a))throw Error("axiom")}
      else{
        if(!Number.isInteger(v.p)||!Number.isInteger(v.q)||v.p>=j||v.q>=j||
          lines[v.q].f!==imp(lines[v.p].f,v.f))throw Error("MP");
      }
    }
  }
  let duplicateCases=0,rawLines=0,keptLines=0;
  for(let i=0;i<200;i++){
    let a="a"+rnd(10),p=imp(a,a),lines=[{k:"ax",a,b:a,f:p}],theorems=[0];
    for(let j=0;j<40;j++){
      let l=theorems[rnd(theorems.length)],A=lines[l].f,B="b"+rnd(10),C=imp(B,A);
      lines.push({k:"ax",a:A,b:B,f:imp(A,C)});
      lines.push({k:"mp",p:l,q:lines.length-1,f:C});
      theorems.push(lines.length-1);
      if(rnd(3)===0)lines.push({...lines[0]});
    }
    check(lines);const target=lines[theorems[theorems.length-1]].f;
    const out=normalize(lines,target);check(out);
    if(out[out.length-1].f!==target||new Set(out.map(x=>x.f)).size!==out.length)throw Error("normalization");
    const t=BigInt(lines.reduce((s,l)=>s+l.f.length,0));
    // 64 is an upper bound for the alphabet in this test.
    for(let j=1n;j<=5n;j++)if(BigInt(out.length)>64n**j+t/j)throw Error("count");
    duplicateCases++;rawLines+=lines.length;keptLines+=out.length;
  }
  // Exact finite arithmetic of the layer-cost cancellation, across huge budgets.
  const bits=t=>t.toString(2).length;
  let cancellationChecks=0,maxRatio=0;
  for(const a of [2n,4n,16n,64n,256n])for(let e=16;e<=1024;e+=8){
    const t=1n<<BigInt(e);
    let j=1n,v=a;
    while((v*a)*(v*a)<=t){v*=a;j++;}
    const m=v+t/j;
    for(const q of [1n,100n,t/4n,t]){
      // Use a concrete illustrative normalization constant 8, not the unknown
      // actual constant in Buss's theorem.
      const x=8n*m+q+1n,D=1n<<BigInt(bits(x-1n));
      const lhs=D*BigInt(bits(D)+1),rhs=t+(q+1n)*BigInt(bits(q+1n)+1);
      if(lhs>4096n*rhs)throw Error("budget cancellation");
      const ratio=Number(lhs*1000n/rhs)/1000;
      maxRatio=Math.max(maxRatio,ratio);cancellationChecks++;
    }
  }
  return {formulas,evaluations,coherence,quantifierClauses,repeatedBinderCases,duplicateCases,rawLines,keptLines,cancellationChecks,maxIllustrativeCancellationRatio:maxRatio,scope:"Finite-model semantic and small propositional MP tests; arithmetic of illustrative costs only, not PA proofs, Buss normalization or a proof-length verification."};
}
console.log(JSON.stringify(replay(),null,2));
