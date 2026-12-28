// Common limits in the eight-coordinate example, note 09.
// Run node collision.js. No third-party packages, heuristics or modular rank.
// Coefficients are in Z[r] with r^2=r-1, zeta=r^2=r-1.
"use strict";
const assert=require("node:assert/strict");
const {points,det,buildData}=require("./maclane.js");
const labels="AaBbCcDd",data=buildData();
const indices=Array.from({length:256},(_,m)=>Array.from({length:8},(_,i)=>i).filter(i=>(m>>i)&1));
const card=m=>indices[m].length;
const str=m=>indices[m].map(i=>labels[i]).join("");
const mask=s=>[...s].reduce((m,x)=>m|(1<<labels.indexOf(x)),0);
const W=points([0,1]);
const zero=[0n,0n],zeta=[-1n,1n];
const lift=x=>Array.isArray(x)?x.map(BigInt):[BigInt(x),0n];
const nonzero=x=>x[0]!==0n||x[1]!==0n;
const add=([a,b],[c,d])=>[a+c,b+d];
const sub=([a,b],[c,d])=>[a-c,b-d];
const conj=([a,b])=>[a+b,-b];
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c+b*d];
const dot=(x,y)=>x.map((t,i)=>mul(t,y[i])).reduce(add,zero);
function exponent(x){
  let t=conj(x);
  for(let j=0;j<3;j++){
    if(!nonzero(sub(t,x)))return j;
    t=mul(t,zeta);
  }
  assert.fail("Not a cube root of unity.");
}
function rank(rows){
  // Fraction-free elimination with arbitrary precision, over Q[r].
  let T=rows.map(a=>a.slice()),h=0;
  for(let j=0;j<8;j++){
    let k=T.findIndex((a,i)=>i>=h&&nonzero(a[j]));
    if(k<0)continue;
    [T[k],T[h]]=[T[h],T[k]];
    for(let l=h+1;l<T.length;l++)if(nonzero(T[l][j])){
      let a=T[l][j],b=T[h][j];
      for(let i=j;i<8;i++)T[l][i]=sub(mul(b,T[l][i]),mul(a,T[h][i]));
    }
    h++;
  }
  return h;
}
const bases=data.triples.map((s,i)=>({s,i,m:mask(s),p:lift(det(...[...s].map(x=>W[x])))}));
const at=Object.fromEntries(bases.map(b=>[b.m,b]));
const independent=m=>card(m)<3||!!at[m];
let circuits=[];
for(let m=0;m<256;m++){
  const L=indices[m];
  if(independent(m)||L.some(i=>!independent(m^(1<<i))))continue;
  // Complete a minimal dependence to four columns, of which precisely
  // the members of the circuit have nonzero signed cofactors.
  const ext=[];
  for(let r=0;r<256;r++)if(!(r&m)&&card(r|m)===4){
    const seq=L.map(i=>at[(r|m)^(1<<i)]);
    if(seq.every(Boolean))ext.push(seq);
  }
  assert(ext.length);
  const row=Array(8).fill(zero),cols=indices[ext[0][0].m|m];
  for(let k=0;k<L.length;k++){
    const j=L[k],v=ext[0][k].p;
    row[j]=cols.indexOf(j)%2===0?v:sub(zero,v);
    assert(nonzero(row[j]));
  }
  for(let i=0;i<3;i++){
    const coord=[...labels].map(c=>lift(W[c][i]));
    assert(!nonzero(dot(row,coord)));
  }
  circuits.push({m,L,ext,row,exp:row.map(x=>nonzero(x)?exponent(x):null)});
}
assert.equal(bases.length,48);assert.equal(circuits.length,38);
assert.equal(circuits.filter(c=>c.L.length===3).length,8);
assert.equal(rank(circuits.map(c=>c.row)),5);
let witnesses=0;
// Distinct relations through a pair, on that pair plus three independent columns.
for(let i=0;i<8;i++)for(let j=i+1;j<8;j++){
  let q=(1<<i)|(1<<j),ok=false;
  for(let b of bases)if(!(b.m&q)){
    const test=circuits.filter(c=>(c.m&q)===q && !(c.m&~(q|b.m)));
    for(let x of test)for(let y of test)
      if(nonzero(sub(mul(x.row[i],y.row[j]),mul(x.row[j],y.row[i]))))ok=true;
  }
  assert(ok);witnesses++;
}
console.log("48 bases, 38 exact signed circuit vectors,",witnesses,"pair witnesses.");

// For fixed levels prepare all exchanges conditional on each surviving
// circuit. Within each complete subgraph a star suffices for component counts.
function testsFor(w){
  let tests=[];
  for(let c of circuits){
    const h=Math.max(...c.L.map(i=>w[i]));
    const top=c.L.filter(i=>w[i]===h);
    if(top.length<2)continue;
    const ix=top.map(i=>c.L.indexOf(i));
    const moves=c.ext.flatMap(seq=>ix.slice(1).map(k=>[seq[ix[0]].i,seq[k].i]));
    tests.push({h,top,ev:top.map(i=>c.exp[i]),moves,c});
  }
  return tests;
}
function possible(t,u){
  let x=u[t.top[0]]+t.ev[0];
  for(let j=1;j<t.top.length;j++)if((u[t.top[j]]+t.ev[j]-x)%3!==0)return false;
  return true;
}
const parent=new Uint8Array(48);
function root(i){while(i!==parent[i])i=parent[i];return i}
function groups(){
  return [...new Set(bases.map(b=>root(b.i)))].map(id=>bases.filter(b=>root(b.i)===id));
}
function merge(tests,u){
  for(let i=0;i<48;i++)parent[i]=i;
  let n=48;
  for(let t of tests)if(possible(t,u)){
    for(let [i,j]of t.moves){
      const a=root(i),b=root(j);
      if(a!==b){parent[a]=b;n--}
    }
  }
  return n;
}
let checks=0;
// Try removing a relation, not just an individual edge. All edges linked
// by a single relation and its maximal level necessarily move together.
function ruleOut(tests,u,n){
  assert(n===18||n===19);
  const ok=tests.filter(t=>possible(t,u)),bad=tests.filter(t=>!possible(t,u));
  const essential=ok.filter(t=>merge(ok.filter(x=>x!==t),u)>=20);
  function contradiction(forced,r,nb){
    assert.equal(rank(forced.map(t=>t.c.row)),r);
    const conflicts=bad.filter(t=>{
      const rows=forced.filter(z=>z.h<=t.h).map(x=>x.c.row);
      return rank(rows)===rank(rows.concat([t.c.row]));
    });
    assert.equal(conflicts.length,nb);
    checks++;
  }
  if(n===19){
    assert.equal(ok.length,25);assert.equal(essential.length,7);
    contradiction(essential,5,13);
  }else{
    const marginal=ok.filter(t=>merge(ok.filter(x=>x!==t),u)===19);
    assert.equal(ok.length,11);assert.equal(essential.length,2);assert.equal(marginal.length,3);
    for(const t of marginal){
      // Removing either of the other two alone gives 19. Removing both gives 20.
      const pair=marginal.filter(x=>x!==t);
      assert.equal(merge(ok.filter(x=>!pair.includes(x)),u),20);
      contradiction(essential.concat(pair),4,9);
    }
  }
}
let orders=0,probes=0,counts=Array(49).fill(0);
function oneOrder(levels){
  orders++;
  const w=Array(8);
  levels.forEach((g,h)=>indices[g].forEach(i=>w[i]=h));
  // Normalize the smallest index of each level to 0. No permutation quotient.
  const free=levels.flatMap(g=>indices[g].slice(1));
  const tests=testsFor(w),u=Array(8).fill(0);
  function visit(k){
    if(k<free.length){
      for(let h=0;h<3;h++){u[free[k]]=h;visit(k+1)}
      return;
    }
    probes++;
    const n=merge(tests,u);
    counts[n]++;
    if(n<20)ruleOut(tests,u,n);
  }
  visit(0);
}
function levels(left,L){
  if(left===0)return oneOrder(L);
  for(let g=left;g;g=(g-1)&left)levels(left^g,L.concat(g));
}
levels(255,[]);
assert.equal(orders,545835);assert.equal(probes,10491885);
assert.equal(counts[18],72);assert.equal(counts[19],8);assert.equal(checks,224);
console.log("Ordered level partitions:",orders,"normalized phase tests:",probes);
console.log("18 / 19 components before the span check:",counts[18],counts[19],
            "all lower-bound cases excluded:",checks);

// Actual simultaneous limit via two translations, all coordinates at one level.
const b=[0,0,0,1,[0,1],7,-6,1].map(lift);
const u=[0,0,0,1,2,1,1,1],tests=testsFor(Array(8).fill(0));
const stay=tests.filter(t=>!nonzero(dot(t.c.row,b)));
assert.deepEqual(stay.map(t=>str(t.c.m)).sort(),["ABbC","bcD","Abd","BCd","AcDd"].sort());
for(let t of stay)assert(possible(t,u));
assert.equal(merge(stay,u),20);
const sizes=groups().map(g=>g.length).sort((a,b)=>a-b);
assert.deepEqual(sizes,[...Array(11).fill(1),...Array(7).fill(3),8,8]);
console.log("Witness circuits:",stay.map(t=>str(t.c.m)).join(" "));
console.log("20 actual components, basis counts:",sizes.join(" "));
console.log("PASS: finite lower-bound exclusions and upper-bound graph.");
