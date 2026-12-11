// Finite replay for weighted Boolean tree partition and context composition.
function replay(){
  let s=0x715ed417;
  const rnd=n=>{s^=s<<13;s^=s>>>17;s^=s<<5;return (s>>>0)%n};
  const atoms=["a","b","cd","ee","ab","x012345678901234567890123456789"];
  const H={kind:"hole"};
  const A=x=>({kind:"atom",x}), N=x=>({kind:"not",x}), B=(k,x,y)=>({kind:k,x,y});
  function tree(d){if(!d||rnd(5)===0)return A(atoms[rnd(atoms.length)]);return rnd(4)===0?N(tree(d-1)):B(["imp","and","or"][rnd(3)],tree(d-1),tree(d-1))}
  const children=t=>t.kind==="atom"||t.kind==="hole"?[]:t.kind==="not"?[t.x]:[t.x,t.y];
  const chars=t=>t.kind==="atom"?t.x.length: t.kind==="hole"?0:1;
  function mass(t){return chars(t)+children(t).reduce((a,x)=>a+mass(x),0)}
  function spell(t){if(t.kind==="atom")return "["+t.x+"]";if(t.kind==="hole")return "#";if(t.kind==="not")return "(!"+spell(t.x)+")";return "("+t.kind+spell(t.x)+spell(t.y)+")"}
  function plug(c,t){if(c.kind==="hole")return t;if(c.kind==="atom")return c;if(c.kind==="not")return N(plug(c.x,t));return B(c.kind,plug(c.x,t),plug(c.y,t))}
  function val(t,e,h){if(t.kind==="atom")return e[t.x];if(t.kind==="hole")return h;if(t.kind==="not")return !val(t.x,e,h);let x=val(t.x,e,h),y=val(t.y,e,h);return t.kind==="imp"?(!x||y):t.kind==="and"?(x&&y):(x||y)}
  function cut(t,h){
    let pieces=[],leaves=0,branches=0,chains=0;
    function rec(t){
      if(mass(t)<h){pieces.push({k:"small",t});return {k:"small",t}}
      let ch=children(t),big=ch.filter(x=>mass(x)>=h);
      if(!big.length){leaves++;let k=t.kind==="atom"?"heavyatom":"small";pieces.push({k,t});return {k,t}}
      if(big.length===2){branches++;let x=rec(t.x),y=rec(t.y);pieces.push({k:"join"});return {k:"join",op:t.kind,x,y}}
      chains++;
      let c=H,p=t,w=0,segs=[];
      while(true){
        let bs=children(p).filter(x=>mass(x)>=h);
        if(bs.length!==1)break;
        let v=bs[0],loc=p.kind==="not"?N(H):p.x===v?B(p.kind,H,p.y):B(p.kind,p.x,H);
        let m=mass(loc); if(m<=0||m>h)throw Error("local weight");
        c=plug(c,loc);w+=m;p=v;
        if(w>=h){segs.push(c);pieces.push({k:"context",t:c});c=H;w=0}
      }
      if(w){segs.push(c);pieces.push({k:"context",t:c})}
      let z=rec(p);for(let i=segs.length-1;i>=0;i--)z={k:"apply",c:segs[i],x:z};
      return z;
    }
    let d=rec(t);
    function expand(x){if(x.k==="small"||x.k==="heavyatom")return x.t;if(x.k==="join")return B(x.op,expand(x.x),expand(x.y));return plug(x.c,expand(x.x))}
    if(spell(expand(d))!==spell(t))throw Error("reconstruct");
    const K=mass(t);
    if(leaves>Math.floor(K/h)||branches>Math.max(0,leaves-1))throw Error("heavy skeleton");
    if(pieces.length>8*Math.ceil(K/h)+2)throw Error("piece count");
    for(const z of pieces)if(z.k==="small"||z.k==="context")if(mass(z.t)>2*h+2)throw Error("piece size");
    function ev(x,e){if(x.k==="small"||x.k==="heavyatom")return val(x.t,e,false);if(x.k==="apply")return val(x.c,e,ev(x.x,e));let a=ev(x.x,e),b=ev(x.y,e);return x.op==="imp"?(!a||b):x.op==="and"?(a&&b):(a||b)}
    return {d,pieces,ev,leaves,branches,chains};
  }
  let trees=0,cuts=0,pieces=0,assignments=0,contexts=0,maxPieceRatio=0;
  for(let i=0;i<600;i++){
    let t=tree(3+rnd(5)),K=mass(t);
    for(const h of [2,5,11,19,40]){
      let d=cut(t,h);cuts++;pieces+=d.pieces.length;contexts+=d.pieces.filter(x=>x.k==="context").length;
      maxPieceRatio=Math.max(maxPieceRatio,d.pieces.length/(K/h+1));
      for(let j=0;j<16;j++){let e=Object.fromEntries(atoms.map(a=>[a,Boolean(rnd(2))]));if(d.ev(d.d,e)!==val(t,e,false))throw Error("semantic replay");assignments++}
    }
    trees++;
  }
  // Compressed monadic contexts: each is a pair of Boolean outputs at hole=0,1.
  // Compare composition with explicit substitution on small chains.
  let composeChecks=0;
  for(let i=0;i<1500;i++){
    let e=Object.fromEntries(atoms.map(a=>[a,Boolean(rnd(2))]));
    let c=H,d=H;
    for(let j=0;j<1+rnd(13);j++){let a=A(atoms[rnd(atoms.length)]);let x=rnd(2)?B("imp",a,H):B("imp",H,a);if(rnd(3)===0)x=N(x);c=plug(c,x)}
    for(let j=0;j<1+rnd(13);j++){let a=A(atoms[rnd(atoms.length)]);let x=rnd(2)?B("and",a,H):B("or",H,a);d=plug(d,x)}
    let C=[val(c,e,false),val(c,e,true)],D=[val(d,e,false),val(d,e,true)];
    for(let b=0;b<2;b++){if(val(plug(c,d),e,Boolean(b))!==C[Number(D[b])])throw Error("compose");composeChecks++}
  }
  // Huge chain of alternating implication and negation contexts, repeated by
  // doubling. The summary is exact composition of unary Boolean maps.
  let len=1n,f=[true,false];
  for(let j=0;j<180;j++){f=[f[Number(f[0])],f[Number(f[1])]];len*=2n}
  if(f[0]!==false||f[1]!==true||len!==(1n<<180n))throw Error("huge context");
  return {trees,cuts,pieces,contexts,assignments,composeChecks,maxPieceRatio,hugeContextRepetitions:len.toString(),scope:"Finite weighted Boolean microcontext reconstruction and evaluation checks; no generated PA proof or proof-length verification."};
}
console.log(JSON.stringify(replay(),null,2));
