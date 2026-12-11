// Exact finite replay for the independent-stream caterpillar construction.
function replay(){
  // Combinatorial replay only. No PA proof-file or proof-length checker.
  let state=0xb451a1f3;
  const rnd=n=>{state^=state<<13;state^=state>>>17;state^=state<<5;return (state>>>0)%n};
  let windowChecks=0,explicitTrees=0,truthChecks=0,spineChecks=0;
  const exp=(a,b,x)=>!a||!(!x||b)||b; // a -> ((x -> b) -> b)
  const step=(a,b,x)=>!a||((x&&!b)||b);
  // The two formulas above agree; both preserve truth.
  for(let a of [false,true])for(let b of [false,true])for(let x of [false,true]){
    if(exp(a,b,x)!==step(a,b,x))throw Error("layer truth table");
    if(x&&!exp(a,b,x))throw Error("truth preservation");
  }
  const A=["a","b"], B=["c","d"], C="e";
  const I=(x,y)=>({x,y});
  const serialize=t=>typeof t==="string"?t:"(>"+serialize(t.x)+serialize(t.y)+")";
  function spine(t){
    let w=[];
    while(typeof t!=="string"){
      let l=typeof t.x==="string",r=typeof t.y==="string";
      if(l&&r){w.push("E"+t.x+t.y);break}
      if(l===r)throw Error("not a caterpillar");
      if(l){w.push("R"+t.x);t=t.y}else{w.push("L"+t.y);t=t.x}
    }
    return w;
  }
  function decode(w){
    if(w.length%3!==1||w[w.length-1]!=="Eee")throw Error("terminal");
    let s="";
    for(let j=0;j+1<w.length;j+=3){
      let a=A.indexOf(w[j].slice(1)),b=B.indexOf(w[j+1].slice(1));
      if(a<0||b<0||w[j][0]!=="R"||w[j+1][0]!=="L"||w[j+1]!==w[j+2])throw Error("spine block");
      s+=String(2*a+b);
    }return s;
  }
  const val=(t,e)=>typeof t==="string"?e[t]:!val(t.x,e)||val(t.y,e);
  for(let r=1;r<=6;r++){
    const p=2**r,q=p+1,N=p*q;
    const u=("0".repeat(p-1)+"1").repeat(q),v=("0".repeat(q-1)+"1").repeat(p);
    let z="";
    for(let i=0;i<N;i++)z+=String(2*Number(u[i])+Number(v[i]));
    const set=new Set();
    for(let i=0;i<=N-q;i++){let w=z.slice(i,i+q);if(set.has(w))throw Error("window collision");set.add(w);windowChecks++;}
    if(set.size!==p*p||Math.ceil(set.size/(q-1))!==p)throw Error("SLP lower-bound constant");
    // Explicit tree reconstruction for small r only (avoid recursion limits).
    if(r<=3){
      let t=I(C,C),prefix="",suffix="";
      for(let i=N-1;i>=0;i--)t=I(A[Number(u[i])],I(I(t,B[Number(v[i])]),B[Number(v[i])]));
      for(let i=0;i<N;i++)prefix+="(>"+A[Number(u[i])]+"(>(>";
      for(let i=N-1;i>=0;i--){let b=B[Number(v[i])];suffix+=b+")"+b+"))";}
      if(serialize(t)!==prefix+"(>ee)"+suffix)throw Error("independent streams spelling");
      if(decode(spine(t))!==z)throw Error("spine convolution");
      spineChecks++;explicitTrees++;
      for(let i=0;i<32;i++){let e=Object.fromEntries([...A,...B,C].map((a,j)=>[a,Boolean(i&(1<<j))]));if(!val(t,e))throw Error("not tautological");truthChecks++}
    }
  }
  // Construct paid binary grammars for the independent streams. Actual
  // expansion is unnecessary: track lengths exactly.
  function build(r){
    const rules=[];
    const leaf=s=>{rules.push({lit:s});return rules.length-1};
    const cat=(a,b)=>{rules.push({a,b});return rules.length-1};
    function repeat(a,n){let v=null,x=a;while(n){if(n&1n)v=v===null?x:cat(v,x);n>>=1n;if(n)x=cat(x,x)}if(v===null)throw Error("zero repetition");return v}
    const p=1n<<BigInt(r),q=p+1n,z=leaf("0"),o=leaf("1");
    const u=repeat(cat(repeat(z,p-1n),o),q),v=repeat(cat(repeat(z,q-1n),o),p);
    const len=[];
    for(const a of rules)len.push(a.lit!==undefined?1n:len[a.a]+len[a.b]);
    if(len[u]!==p*q||len[v]!==p*q)throw Error("stream length");
    let cost=0;
    function id(i){const b=(i+1).toString(2);return "u"+"0".repeat(b.length-1)+b+":"}
    for(let i=0;i<rules.length;i++){const a=rules[i];cost+=6+id(i).length+(a.lit!==undefined?1:id(a.a).length+id(a.b).length)}
    cost+=id(u).length+id(v).length;
    return {r,rules:rules.length,cost,N:(p*q).toString(),lower:p.toString()};
  }
  const big=[8,16,32,64,128,256].map(build);
  // Test the separable unary-map evaluation formula. The nonconstant
  // relation is equality of finite tags; the flip factors XOR-separate.
  let pairedChecks=0,absorbingChecks=0,noAbsorptionChecks=0;
  for(let it=0;it<3000;it++){
    const l=1+rnd(5),r=1+rnd(5),tagL=Array.from({length:l},()=>rnd(3)),tagR=Array.from({length:r},()=>rnd(3));
    const flipL=Array.from({length:l},()=>rnd(2)),flipR=Array.from({length:r},()=>rnd(2));
    const c=Array.from({length:l},()=>Array.from({length:r},()=>rnd(2)));
    const n=1+rnd(40),U=[],V=[];
    for(let i=0;i<n;i++){
      let a=rnd(l),b=rnd(r);
      if(it%3===0){let options=tagR.map((t,j)=>t===tagL[a]?j:-1).filter(j=>j>=0);if(options.length)b=options[rnd(options.length)]}
      U.push(a);V.push(b);
    }
    let stop=U.findIndex((a,i)=>tagL[a]!==tagR[V[i]]);
    const cut=stop===-1?n:stop;
    let parity=0;
    for(let i=0;i<cut;i++)parity^=flipL[U[i]]^flipR[V[i]];
    for(let x=0;x<2;x++){
      let d=x;for(let i=n-1;i>=0;i--){let a=U[i],b=V[i];d=tagL[a]===tagR[b]?d^flipL[a]^flipR[b]:c[a][b]}
      let s=(stop===-1?x:c[U[stop]][V[stop]])^parity;
      if(d!==s)throw Error("separable unary-map summary");
      pairedChecks++;if(stop===-1)noAbsorptionChecks++;else absorbingChecks++;
    }
  }
  return {windowChecks,explicitTrees,truthChecks,spineChecks,pairedChecks,absorbingChecks,noAbsorptionChecks,hugeStreamGrammars:big,scope:"Exact finite windows, formula reconstruction, truth tables, stream lengths and unary-map recurrence tests. No PA proof production, monadic grammar minimization, or metamathematical theorem verification."};
}
console.log(JSON.stringify(replay(),null,2));
