// Cross-check for note 09, independent of maclane.js and collision.js.
// Enumerate ordered partitions by inserting one element at a time.
// All arithmetic in coefficient pairs uses integers below safe bounds.
"use strict";
const assert = require("node:assert/strict");
const add=([a,b],[c,d])=>[a+c,b+d], minus=([a,b])=>[-a,-b],sub=(x,y)=>add(x,minus(y)),mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c+b*d], conj=([a,b])=>[a+b,-b],eq=([a,b],[c,d])=>a===c&&b===d,zero=([a,b])=>a===0&&b===0;
const X=[0,1],O=[0,0],I=[1,0],Y=conj(X),Z=mul(X,X);
const label="AaBbCcDd",P=[[I,O,O],[O,I,O],[O,O,I],[I,I,I],[I,X,I],[I,O,X],[O,I,Y],[Y,I,I]];
const range=n=>Array.from({length:n},(_,i)=>i);
const bits=i=>range(8).filter(j=>i>>j&1),mask=A=>A.reduce((s,i)=>s | 1<<i,0),show=A=>A.map(i=>label[i]).join('');
const det2=([a,b,c],[d,e,f],u,v)=>sub(mul([a,b,c][u],[d,e,f][v]),mul([a,b,c][v],[d,e,f][u]))
const det3=(i,j,k)=>add(add(mul(P[i][0],det2(P[j],P[k],1,2)),mul(P[i][1],det2(P[j],P[k],2,0))),mul(P[i][2],det2(P[j],P[k],0,1)));
const ephase=c=>{assert(!zero(c));for(let e=0,d=conj(c);e<=2;e++,d=mul(d,Z))if(eq(c,d))return e;throw new Error("bad phase "+c)}
const triples=range(256).map(bits).filter(x=>x.length===3), bases=triples.filter(A=>!zero(det3(...A))),bidx=Object.fromEntries(bases.map((a,i)=>[mask(a),i]));
const c3=triples.filter(A=>zero(det3(...A))),c4=range(256).map(bits).filter(x=>x.length===4&&!c3.some(a=>a.every(i=>x.includes(i))));
assert.equal(bases.length,48);assert.equal(c3.length,8);assert.equal(c4.length,30);
console.log("non-bases",c3.map(show).join(" "));
function circ(C){
  let e=0;while(C.length===3&&zero(det3(C[0],C[1],e)))e++;
  const coeff=range(8).map(i=>{let h=C.indexOf(i);if(h===-1)return O;
    let D=C.filter(j=>j!==i);if(C.length===3)D.push(e);let d=det3(...D);return h%2?minus(d):d});
  for(let j=0;j<3;j++)assert(zero(range(8).map(i=>mul(coeff[i],P[i][j])).reduce(add)));
  const phases=coeff.map(c=>zero(c)?-1:ephase(c));
  assert(C.every(i=>phases[i]!==-1));
  return {C,coeff,phases,n:show(C),edges:[],top:[],level:0};
}
const cs=c3.concat(c4).map(circ);
for(let b=0;b<bases.length;b++) for(let c=b+1;c<bases.length;c++){
   let bb=mask(bases[b]),cc=mask(bases[c]),pair=bits(bb^cc);
   if(pair.length!==2)continue;
   const circ0=cs.filter(({C})=>(mask(C)&(bb|cc))===mask(C));
   assert.equal(circ0.length,1);assert(pair.every(i=>circ0[0].C.includes(i)));
   circ0[0].edges.push([b,c,...pair]);
}
assert.equal(cs.reduce((a,c)=>a+c.edges.length,0),300);
const dsu=new Int8Array(48),roots=new Int8Array(48);
function find(a){let b=a;while(dsu[b]!==b)b=dsu[b];while(dsu[a]!==a){let k=dsu[a];dsu[a]=b;a=k}return b}
function count(list){
   for(let i=0;i<48;i++)dsu[i]=i;
   let n=48;
   for(let i=0;i<list.length;i++){
     const edges=list[i].live;
     for(let j=0;j<edges.length;j++){
       const a=find(edges[j][0]),b=find(edges[j][1]);if(a!==b){dsu[a]=b;n--}
     }
   }
   return n;
}
function update(w){
    const tied=[];
    for(let r=0;r<cs.length;r++){
       const c=cs[r],C=c.C;let mx=-1;
       for(let j=0;j<C.length;j++)if(w[C[j]]>mx)mx=w[C[j]];
       c.level=mx;c.top=C.filter(i=>w[i]===mx);
       if(c.top.length>1){c.live=c.edges.filter(e=>w[e[2]]===mx&&w[e[3]]===mx);tied.push(c)}
    }
    return tied;
}
function ok(u,c){const a=c.top,p=c.phases,s=(u[a[0]]+p[a[0]])%3;
  for(let j=1;j<a.length;j++)if((u[a[j]]+p[a[j]])%3!==s)return false;
  return true
}
const stats={tiers:0,all:0,checks:0,small:{},smallTypes:{},min:48};
const bad=[];
function weight(blocks){
  stats.tiers++;
  const u=new Int8Array(8),w=new Int8Array(8),free=[];
  for(let j=0;j<blocks.length;j++)for(let q=0;q<blocks[j].length;q++){
     const i=blocks[j][q];w[i]=j;if(q>0)free.push(i)
  }
  let bound=3**free.length;stats.all+=bound;
  let tied=update(w);
  let coarse=count(tied);if(coarse>=20)return;
  stats.checks+=bound;
  let allowed=[];
  for(let q=0;q<bound;q++){
     if(q>0){for(let i=0;i<free.length;i++){
         if(++u[free[i]]<3)break;
         u[free[i]]=0;
     }}
     allowed.length=0;
     for(let i=0;i<tied.length;i++){const c=tied[i];if(ok(u,c))allowed.push(c)}
     let k=count(allowed);
     if(k<20){let type=k+"-"+allowed.length;stats.smallTypes[type]=(stats.smallTypes[type]||0)+1;
        stats.small[k]=(stats.small[k]||0)+1;bad.push([Array.from(w),Array.from(u)]);}
     if(k<stats.min)stats.min=k;
  }
}
function partitions(i,blocks){
 if(i===8){weight(blocks);return}
 for(let j=0;j<blocks.length;j++){blocks[j].push(i);partitions(i+1,blocks);blocks[j].pop()}
 for(let j=0;j<=blocks.length;j++){blocks.splice(j,0,[i]);partitions(i+1,blocks);blocks.splice(j,1)}
}
console.time("enum");partitions(0,[]);console.timeEnd("enum");console.log(stats);
assert.equal(stats.tiers,545835);assert.equal(stats.all,10491885);
assert.deepEqual(stats.small,{18:72,19:8});


function elimination(A){
   const basis=[];
   function reduce(c){
      let d=c;
      for(let [i,t] of basis){
         if(!zero(d[i])){
           d=d.map((e,j)=>sub(mul(t[i],e),mul(d[i],t[j])));
           assert(d.every(z=>z.every(x=>Number.isSafeInteger(x)&&Math.abs(x)<1000000)))
         }
      }
      return d;
   }
   for (let c of A){let t=reduce(c.coeff),p=t.findIndex(z=>!zero(z));if(p!==-1)basis.push([p,t]);}
   return {rank:basis.length, spans:c=>reduce(c.coeff).every(zero)}
}
function forced(tied,kept){
    let levels=[...new Set(tied.map(c=>c.level))];
    return levels.flatMap(l=>{let B=elimination(kept.filter(c=>c.level<=l));return tied.filter(c=>c.level===l&&B.spans(c))})
}
let summary={},leaves=0;
for(let [w,u] of bad){
  const tied=update(w),a=tied.filter(c=>ok(u,c)),n=count(a),compulsory=a.filter(c=>count(a.filter(d=>d!==c))>=20),forced0=forced(tied,compulsory),bad0=forced0.filter(c=>!a.includes(c));
  let key=[n,a.length,compulsory.length,elimination(compulsory).rank,forced0.length,bad0.length].join('-');
  summary[key]=(summary[key]||0)+1;
  if(n===19){assert.equal(a.length,25);assert.equal(compulsory.length,7);assert.equal(elimination(compulsory).rank,5);assert.equal(bad0.length,13)}
  function branch(have,pool){
      leaves++;
      let needed=forced(tied,have);if(needed.some(x=>!pool.includes(x)))return;
      const rem=pool.filter(c=>!needed.includes(c));
      if(rem.length===0){assert(count(pool)>=20);return}
      const distances=rem.map(c=>count(pool.filter(d=>d!==c))),mx=Math.max(...distances),choice=rem[distances.indexOf(mx)];
      if(mx>=20){branch(needed.concat(rem.filter((_,i)=>distances[i]>=20)),pool);return}
      branch(needed.concat(choice),pool);
      branch(needed,pool.filter(c=>c!==choice));
  }
  branch(compulsory,a)
}
console.log("component-count, allowed-size, forced-by-single-delete-size, rank, closure, forbidden",summary,"DFS nodes",leaves)
const w0=Array(8).fill(0),u0=Array.from("00012111",Number),pair=[O,O,O,I,X,[7,0],[-6,0],I];
const tied0=update(w0),witness=tied0.filter(c=>zero(c.coeff.map((x,i)=>mul(x,pair[i])).reduce(add)));
assert(witness.every(c=>ok(u0,c)));assert.deepEqual(forced(tied0,witness),witness);
assert.equal(count(witness),20);
let sizes={};for(let i=0;i<48;i++){let j=find(i);sizes[j]=(sizes[j]||0)+1}
console.log("witness",witness.map(c=>c.n),elimination(witness).rank,Object.values(sizes).sort((a,b)=>b-a));


const smallstats={};
for(let [w,u] of bad){
   const tied=update(w),a=tied.filter(c=>ok(u,c));if(count(a)!==18)continue;
   const h=a.filter(c=>count(a.filter(d=>d!==c))>=20),m=a.filter(c=>count(a.filter(d=>d!==c))===19);
   assert(h.length===2&&h.every(c=>c.C.length===3));assert(m.length===3&&m.every(c=>c.C.length===3));
   for(let p of m){
      let q=h.concat(m.filter(c=>c!==p)),forbid=forced(tied,q).filter(c=>!a.includes(c)),m2=count(a.filter(c=>c===p||!m.includes(c)));
      let key=[h.length,m.length,m2,elimination(q).rank,forbid.length].join("-");
      smallstats[key]=(smallstats[key]||0)+1;
      assert(m2===20&&forbid.length===9);
   }
}
console.log("18s: indispensable size, marginal size, components after deleting any two marginal, rank after keeping any two, forbidden count",smallstats)


assert.deepEqual(smallstats,{"2-3-20-4-9":216});
assert.deepEqual(Object.values(sizes).sort((a,b)=>b-a),[8,8,3,3,3,3,3,3,3,1,1,1,1,1,1,1,1,1,1,1]);
console.log("PASS: independent finite check for 20.")
