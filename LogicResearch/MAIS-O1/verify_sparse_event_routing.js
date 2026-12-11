// Finite replay: first-visit marking, interval routing, exact first-event traces.
function replay(){
  let seed=0x51c03a97;
  const rnd=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n};
  class G{
    constructor(){this.r=[];this.mem=new Map()}
    add(key,x){if(this.mem.has(key))return this.mem.get(key);let i=this.r.length;this.r.push(x);this.mem.set(key,i);return i}
    leaf(k,a=-1,b=0){return this.add(`${k}:${a}:${b}`,{k,a,b,n:1n,l:k==="L"?1n:0n,marks:BigInt(b)})}
    cat(x,y){let u=this.r[x],v=this.r[y];return this.add(`c:${x}:${y}`,{k:"c",x,y,n:u.n+v.n,l:u.l+v.l,marks:u.marks+v.marks})}
    make(w){if(w.length===1)return this.leaf(w[0].k,w[0].a??-1,w[0].b??0);let j=1+rnd(w.length-1);return this.cat(this.make(w.slice(0,j)),this.make(w.slice(j)))}
    repeat(x,n){for(let i=0;i<n;i++)x=this.cat(x,x);return x}
    expand(i){let t=this.r[i];return t.k==="c"?[...this.expand(t.x),...this.expand(t.y)]:[{k:t.k,a:t.a,b:t.b}]}
    map(i,f,m=new Map()){if(m.has(i))return m.get(i);let t=this.r[i],x=t.k==="c"?this.cat(this.map(t.x,f,m),this.map(t.y,f,m)):f(t);m.set(i,x);return x}
    first(i,kind){let seenNodes=new Set(),seenLabels=new Set(),zero=new Map(),firstNodes=0,skips=0;
      const unmark=j=>this.map(j,t=>this.leaf(t.k,t.a,0),zero);
      const go=j=>{if(seenNodes.has(j)){skips++;return unmark(j)}seenNodes.add(j);firstNodes++;let t=this.r[j];if(t.k==="c")return this.cat(go(t.x),go(t.y));let b=+(t.k===kind&&!seenLabels.has(t.a));if(t.k===kind)seenLabels.add(t.a);return this.leaf(t.k,t.a,b)};
      return {root:go(i),firstNodes,skips,labels:seenLabels.size}
    }
    markedRanks(i){let out=[];const go=(j,o)=>{let t=this.r[j];if(t.marks===0n)return;if(t.k==="c"){go(t.x,o);go(t.y,o+this.r[t.x].n)}else out.push(o)};go(i,0n);return out}
    markL(i,intervals){let visits=0,all=new Map(),none=new Map();const mapAll=j=>this.map(j,t=>this.leaf(t.k,t.a,t.k==="L"?1:t.b),all);
      // Intervals are disjoint half-open ranks in the subsequence of L slots.
      const go=(j,o,is)=>{let t=this.r[j];if(t.l===0n||!is.length)return j;let e=o+t.l;
        if(is.length===1&&is[0][0]<=o&&is[0][1]>=e)return mapAll(j);
        if(t.k!=="c")throw Error("partial single slot");visits++;
        let c=o+this.r[t.x].l,il=is.filter(([a,b])=>a<c&&b>o),ir=is.filter(([a,b])=>a<e&&b>c);
        return this.cat(go(t.x,o,il),go(t.y,c,ir))};
      return {root:go(i,0n,intervals),visits}
    }
  }
  const intervalize=pos=>{let a=[];for(let p of pos){let z=a[a.length-1];if(z&&z[1]===p)z[1]++;else a.push([p,p+1n])}return a};
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const clean=w=>w.map(x=>({k:x.k,a:x.a}));
  function trace(g,u,v){
    // Extract only marked events, propagating prefix N/L parity and slot rank
    // by constant-size summaries of untouched grammar nodes.
    let sums=new Map();const sum=i=>{if(sums.has(i))return sums.get(i);let t=g.r[i],s;if(t.k==="c"){let a=sum(t.x),b=sum(t.y);s={p:a.p^b.p,l:a.l+b.l}}else s={p:+(t.k==="N"||t.k==="L"),l:t.l};sums.set(i,s);return s};
    let deferred=[];function side(i){let t=g.r[i];if(!t.marks)return;if(t.k==="c"){side(t.x);side(t.y)}else deferred.push(t.a)}side(v);
    let j=0,out=[];function walk(i,p){let t=g.r[i];if(!t.marks)return;if(t.k==="c"){walk(t.x,p);walk(t.y,p^sum(t.x).p)}else if(t.b){if(t.k==="R")out.push({k:"R",a:t.a,p});else if(t.k==="L"){if(j>=deferred.length)throw Error("missing side");out.push({k:"L",a:deferred[j++],p})}else throw Error("bad mark")}}
    walk(u,0);if(j!==deferred.length)throw Error("extra side");return {events:out,par:sum(u).p}
  }
  function direct(U,V,bits,c){let j=0,ev=U.map(x=>x.k==="L"?{k:"L",a:V[j++].a}:x);if(j!==V.length)throw Error("input count");let x=c;for(let i=ev.length-1;i>=0;i--){let e=ev[i];if(e.k==="N")x^=1;else if(e.k==="R")x=bits[e.a]?x:1;else x=bits[e.a]?1:x^1}return x}
  const active=(e,b)=>e.k==="R"?!b[e.a]:!!b[e.a];
  let cases=0,valuations=0,projections=0,markChecks=0,correlated=0,intervalTests=0,maxRatio=0;
  for(let z=0;z<1500;z++){
    let a=1+rnd(9),U=[],V=[];
    for(let i=0,n=2+rnd(55);i<n;i++){let q=i===0?0:rnd(3);if(!q){U.push({k:"L"});V.push({k:"S",a:rnd(a)})}else if(q===1)U.push({k:"R",a:rnd(a)});else U.push({k:"N"})}
    const g=new G(),u=g.make(U),v=g.make(V),U0=g.expand(u),V0=g.expand(v),size=g.r.length;
    const R=g.first(u,"R"),S=g.first(v,"S"),F=g.markedRanks(S.root),I=intervalize(F);
    if(F.length!==new Set(V.map(x=>x.a)).size)throw Error("mark count");
    const route=g.markL(R.root,I),U1=g.expand(route.root),V1=g.expand(S.root);
    if(!same(clean(U0),clean(U1))||!same(clean(V0),clean(V1)))throw Error("projection");
    if(!same(U1.filter(x=>x.k==="L").map(x=>x.b),V1.map(x=>x.b)))throw Error("mask projection");
    const check=(w,kind)=>{let seen=new Set();for(let x of w){let b=+(x.k===kind&&!seen.has(x.a));if(x.k===kind)seen.add(x.a);if(x.k===kind&&b!==x.b)throw Error("first occurrence");markChecks++}};
    check(U1,"R");check(V1,"S");projections+=3;
    const T=trace(g,route.root,S.root),D=[];let j=0,p=0;
    for(let x of U1){if(x.b)D.push({k:x.k,a:x.k==="L"?V1[j].a:x.a,p});if(x.k==="L")j++;p^=+(x.k==="N"||x.k==="L")}
    if(!same(T.events,D)||T.par!==p)throw Error("sparse trace");
    if(T.events.length!==new Set(U.filter(x=>x.k==="R").map(x=>x.a)).size+new Set(V.map(x=>x.a)).size)throw Error("trace length");
    // arbitrary, possibly correlated side formulas represented by truth tables
    // on four independent base variables. Also test independent side assignments.
    let tab=Array.from({length:a},()=>rnd(65536));
    for(let b=0;b<16;b++){let bits=tab.map(x=>(x>>b)&1),c=rnd(2),e=T.events.find(x=>active(x,bits)),got=e?1^e.p:c^T.par;
      if(got!==direct(U0,V0,bits,c))throw Error("correlated decision-list");
      const fr=U1.find(x=>x.k==="R"&&!bits[x.a]),fl=V1.find(x=>bits[x.a]);if(fr&&!fr.b||fl&&!fl.b)throw Error("first active marker");valuations++;correlated++}
    for(let b=0;b<(1<<Math.min(a,6));b++){let bits=Array.from({length:a},(_,i)=>(b>>(i%6))&1),c=1,e=T.events.find(x=>active(x,bits)),got=e?1^e.p:c^T.par;if(got!==direct(U0,V0,bits,c))throw Error("decision-list");valuations++}
    const intervals=I.length; if(intervals>F.length)throw Error("runs");
    // Test the path-bound with actual height, and interval lengths exactly.
    let memo=new Map(),height=i=>{if(memo.has(i))return memo.get(i);let t=g.r[i],h=t.k==="c"?1+Math.max(height(t.x),height(t.y)):0;memo.set(i,h);return h};
    if(route.visits>2*intervals*(height(R.root)+1))throw Error("route boundary cost");
    intervalTests++;
    maxRatio=Math.max(maxRatio,(g.r.length-size)/(size+1));cases++;
  }
  // The first occurrence of the second deferred label is at a huge rank.
  // U=(N L R(0))^2^180, then N N L R(1), then (L R(0))^2^180.
  // V=(S(0))^2^180, then S(1), then (S(0))^2^180.
  const g=new G(),n=g.leaf("N"),l=g.leaf("L"),r0=g.leaf("R",0),r1=g.leaf("R",1),s0=g.leaf("S",0),s1=g.leaf("S",1);
  let big=1n<<180n;
  let left=g.repeat(g.cat(g.cat(n,l),r0),180),right=g.repeat(g.cat(l,r0),180),
      u=g.cat(g.cat(left,g.cat(g.cat(n,n),g.cat(l,r1))),right),
      v=g.cat(g.cat(g.repeat(s0,180),s1),g.repeat(s0,180)),before=g.r.length;
  const R=g.first(u,"R"),S=g.first(v,"S"),F=g.markedRanks(S.root);
  if(F.length!==2||F[0]!==0n||F[1]!==big)throw Error("giant first ranks");
  const route=g.markL(R.root,intervalize(F)),T=trace(g,route.root,S.root);
  if(g.r[u].l!==2n*big+1n||g.r[v].n!==2n*big+1n||!same(T.events,[{k:"L",a:0,p:1},{k:"R",a:0,p:0},{k:"L",a:1,p:0},{k:"R",a:1,p:1}])||T.par!==1)throw Error("giant sparse trace");
  return {cases,valuations,projections,markChecks,correlated,intervalTests,maximumObservedExtraRuleRatio:maxRatio,giant:{length:g.r[u].n.toString(),slotLength:g.r[u].l.toString(),firstDeferredRanks:F.map(String),inputRules:before,additionalRules:g.r.length-before,partialRouteNodes:route.visits,trace:T},scope:"Finite structural and Boolean tests; giant case uses BigInt summaries, no expansion; not a PA proof generator or proof-length verification."};
}
console.log(JSON.stringify(replay(),null,2));
