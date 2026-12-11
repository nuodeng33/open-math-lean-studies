// Exact finite replay for packed grammars, Horner affine contexts, and staircase gaps.
function replay() {
  let state=0x8f6b29a3;
  const rnd=n=>{state^=state<<13;state^=state>>>17;state^=state<<5;return (state>>>0)%n};
  const ref=i=>"u"+"0".repeat((i+1).toString(2).length-1)+(i+1).toString(2)+":";
  const spelling=x=>typeof x==="string"?x:ref(x);
  const raw=row=>row.map(spelling).join("");
  const charge=row=>raw(row).length;
  const chars="abcd";
  function compile(defs,fields){
    const k=defs.reduce((s,row,i)=>s+charge(row)+ref(i).length+6,0)+fields.reduce((s,row)=>s+charge(row)+3,0);
    const h=Math.max(1,Math.floor(Math.log(Math.max(k,2))/Math.log(10)/8));
    const rules=[],memo=new Map(),blocks=new Map(),outCache=new Map(),roots=[];
    const add=(key,r)=>{if(memo.has(key))return memo.get(key);let i=rules.length;rules.push(r);memo.set(key,i);return i;};
    const empty=add("empty",{kind:"lit",s:""});
    const lit=c=>add("lit:"+c,{kind:"lit",s:c});
    const cat=(a,b)=>a===empty?b:b===empty?a:add("cat:"+a+","+b,{kind:"cat",a,b});
    const chain=ids=>ids.reduce(cat,empty);
    const atom=x=>typeof x==="string"?lit(x):roots[x];
    let chunks=0,rows=0;
    function build(row){
      rows++;
      let pieces=[],small=[],size=0;
      const flush=()=>{
        if(!small.length)return;
        const key=raw(small);
        if(!blocks.has(key))blocks.set(key,chain(small.map(atom)));
        pieces.push(blocks.get(key));chunks++;small=[];size=0;
      };
      for(const x of row){
        const t=spelling(x).length;
        if(t>h){flush();pieces.push(atom(x));chunks++;continue}
        small.push(x);size+=t;if(size>=h)flush();
      }
      flush();return chain(pieces);
    }
    for(const row of defs)roots.push(build(row));
    let fieldsRoots=[];
    for(const row of fields){const key=raw(row);if(!outCache.has(key))outCache.set(key,build(row));fieldsRoots.push(outCache.get(key));}
    if(chunks>3*Math.floor(k/h)+rows+1)throw Error("chunk bound");
    if(rules.length>5+2*h*blocks.size+chunks)throw Error("binary rule bound");
    return {k,h,rules,roots,fieldsRoots,chunks,distinctBlocks:blocks.size,rows};
  }
  function expand(defs,fields){
    let vals=[];
    const row=x=>x.map(a=>typeof a==="string"?a:vals[a]).join("");
    for(const d of defs)vals.push(row(d));return {defs:vals,fields:fields.map(row)};
  }
  function values(C,mod=null){
    let V=[],base=7n;
    const M=x=>mod===null?x:x%mod;
    for(const r of C.rules){
      if(r.kind==="lit"){V.push({len:BigInt(r.s.length),a:r.s?base:1n,b:r.s?BigInt(chars.indexOf(r.s)+1):0n});continue;}
      const x=V[r.a],y=V[r.b];
      V.push({len:x.len+y.len,a:M(y.a*x.a),b:M(y.a*x.b+y.b)});
    }return V;
  }
  const horner=(s,x=0n,mod=null)=>{for(const c of s){x=7n*x+BigInt(chars.indexOf(c)+1);if(mod!==null)x%=mod;}return x};
  let grammars=0,fieldChecks=0,ruleChecks=0,positiveEqualities=0,packingMax=0;
  for(let j=0;j<400;j++){
    const defs=[];
    for(let i=0;i<5+rnd(13);i++){
      let row=[];
      for(let n=0;n<rnd(11)+1;n++)row.push(i&&rnd(3)===0?rnd(i):chars[rnd(chars.length)]);
      defs.push(row);
    }
    const fields=[];
    for(let i=0;i<12;i++){let r=[];for(let j=0;j<1+rnd(10);j++)r.push(rnd(2)?rnd(defs.length):chars[rnd(chars.length)]);fields.push(r);}
    fields.push([...fields[0]],[]); 
    const C=compile(defs,fields),X=expand(defs,fields),V=values(C),S=[];
    for(let i=0;i<C.rules.length;i++){
      const r=C.rules[i];S.push(r.kind==="lit"?r.s:S[r.a]+S[r.b]);
      const x=BigInt(rnd(100));if(V[i].len!==BigInt(S[i].length)||V[i].a*x+V[i].b!==horner(S[i],x))throw Error("Horner affine identity");
      ruleChecks++;
    }
    for(let i=0;i<defs.length;i++)if(S[C.roots[i]]!==X.defs[i])throw Error("definition root");
    for(let i=0;i<fields.length;i++){let r=C.fieldsRoots[i];if(S[r]!==X.fields[i]||V[r].b!==horner(X.fields[i]))throw Error("field root");fieldChecks++;}
    for(let i=0;i<fields.length;i++)for(let l=i+1;l<fields.length;l++)if(X.fields[i]===X.fields[l]){
      let u=V[C.fieldsRoots[i]],v=V[C.fieldsRoots[l]];
      if(u.a!==v.a||u.b!==v.b)throw Error("positive equality");positiveEqualities++;
    }
    packingMax=Math.max(packingMax,C.rules.length*Math.log2(C.k+2)/C.k);
    grammars++;
  }
  // Huge independent descriptions: (ab)^2^100 = a(ba)^(2^100-1)b.
  // Test exact length and periodic phase without expanding. Mod checks are supplemental.
  const d=[["a","b"],["b","a"],[]];let ab=0,ba=1,minus=2;
  for(let i=0;i<100;i++){
    d.push([ab,ab]);ab=d.length-1;
    d.push([ba,minus]);minus=d.length-1;
    d.push([ba,ba]);ba=d.length-1;
  }
  const f=[[ab],["a",minus,"b"]],C=compile(d,f);
  const phase=[];
  for(const r of C.rules){
    if(r.kind==="lit")phase.push({n:BigInt(r.s.length),ok:[r.s===""||r.s==="a",r.s===""||r.s==="b"]});
    else{let a=phase[r.a],b=phase[r.b];phase.push({n:a.n+b.n,ok:[0,1].map(p=>a.ok[p]&&b.ok[(p+Number(a.n%2n))%2])});}
  }
  const u=C.fieldsRoots[0],v=C.fieldsRoots[1],L=1n<<101n;
  if(phase[u].n!==L||phase[v].n!==L||!phase[u].ok[0]||!phase[v].ok[0])throw Error("huge exact periodic equality");
  let modularChecks=0;
  for(let j=0;j<200;j++){const m=BigInt(2+rnd(1000000)),a=values(C,m);if(a[u].a!==a[v].a||a[u].b!==a[v].b)throw Error("huge modular");modularChecks++;}
  // Toy staircase replay, not an evaluation of PA proof lengths.
  let gapChecks=0;
  for(let j=0;j<1000;j++){
    const N=1+rnd(9),g=2+rnd(6),changes=[];
    for(let i=0;i<N;i++)changes.push({a:BigInt(1+rnd(3000)),v:BigInt(1+rnd(100))});
    const F=x=>changes.reduce((y,c)=>c.a<=x&&c.v>y?c.v:y,0n);
    const U=x=>100n+x*x;
    let a=BigInt(2+rnd(10)),found=false;
    for(let i=0;i<=N;i++){
      let b=BigInt(g)*(U(a)+a+1n);
      if(F(a)===F(b)){if(F(b)*BigInt(g)>b||b<BigInt(g)*a)throw Error("gap bound");found=true;break;}a=b;
    }
    if(!found)throw Error("pigeonhole");gapChecks++;
  }
  return {grammars,fieldChecks,ruleChecks,positiveEqualities,maximumObservedNormalizedRuleRatio:packingMax,hugeWordLength:L.toString(),hugeWordRules:C.rules.length,modularChecks,gapChecks,scope:"Finite abstract string and arithmetic recurrences; huge equality via exact periodic phase and length, supplemental residues. Not a PA proof-file checker or metatheorem verification."};
}
console.log(JSON.stringify(replay(),null,2));
