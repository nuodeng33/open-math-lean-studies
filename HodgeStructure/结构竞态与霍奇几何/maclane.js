// Exact finite checks for the eight-coordinate example. Run: node maclane.js
// Verification scope: determinants, permutation, all two-colourings allowed by
// the rank-two contraction test. No library or floating point root finder.
"use strict";
const assert=require("node:assert/strict");
// a + b t, t^2=t-1. All intermediate integers in these 3x3 calculations
// are tiny, but check safe integer bounds anyway.
const sc=x=>Array.isArray(x)?x:[x,0];
const add=(x,y)=>sc(x).map((a,i)=>a+sc(y)[i]);
const sub=(x,y)=>sc(x).map((a,i)=>a-sc(y)[i]);
const mul=(x,y)=>{const [a,b]=sc(x),[c,d]=sc(y);
  const z=[a*c-b*d,a*d+b*c+b*d]; assert(z.every(Number.isSafeInteger));return z};
function det([a,b,c],[d,e,f],[g,h,i]){
  return add(sub(mul(a,sub(mul(e,i),mul(f,h))),mul(b,sub(mul(d,i),mul(f,g)))),
             mul(c,sub(mul(d,h),mul(e,g))));
}
function points(t){
  const q=sub(1,t);
  assert.deepEqual(mul(q,t),[1,0]);
  return {A:[1,0,0],a:[0,1,0],B:[0,0,1],b:[1,1,1],
          c:[1,0,t],C:[1,t,1],D:[0,1,q],d:[q,1,1]};
}
const perm={A:"a",a:"A",B:"B",b:"b",C:"d",d:"C",D:"c",c:"D"};
const canonical=s=>[...s].sort().join("");
function checkCoordinates(D){
  for(const t of [[0,1],[1,-1]]){
    const V=points(t),W=points(sub(1,t)), nb=[];
    for(const x of D.names){
      const [a,b,c]=V[perm[x]];
      assert.deepEqual([b,a,c].map(sc),W[x].map(sc));
    }
    for(let i=0;i<8;i++)for(let j=i+1;j<8;j++)for(let k=j+1;k<8;k++){
      const s=D.names[i]+D.names[j]+D.names[k];
      if(det(...[...s].map(x=>V[x])).every(a=>a===0))nb.push(canonical(s));
    }
    assert.deepEqual(nb.sort(),D.dep.map(canonical).sort());
    console.log("t = "+(t[0]===0?"r":"1 - r")+", where r^2-r+1=0. Eight nonbases verified, frame involution swaps roots.");
  }
}
function buildData(){
const names='AaBbCcDd',dep=['ACD','acd','BCd','bcD','ABc','abC','Abd','aBD'];
const norm=s=>[...s].sort().join('');
const forbidden=dep.map(norm);const triples=[];
for(let i=0;i<8;i++)for(let j=i+1;j<8;j++)for(let k=j+1;k<8;k++){
 let s=names[i]+names[j]+names[k];if(!forbidden.includes(norm(s)))triples.push(s)
}
const local=[];
for(const x of names){
 const rest=[...names].filter(i=>i!==x);
 const edges=triples.map((s,i)=>[s,i]).filter(([s,i])=>s.includes(x)).map(([s,i])=>[...s.replace(x,''),i]);
 const valid=new Set();
 function rec(colors,k) {
  if(colors.length===7) {
   const mask=edges.reduce((m,[a,b],i)=>m|((colors[rest.indexOf(a)]&&colors[rest.indexOf(b)]&&colors[rest.indexOf(a)]!==colors[rest.indexOf(b)])?1<<i:0),0);
   for(const f of forbidden)if(f.includes(x)){
     let [a,b]=f.replace(x,'').split('').map(c=>colors[rest.indexOf(c)]);
     if(a&&b&&a!==b)return
   }
   valid.add(mask);return
  }
  for(let c=0;c<=k+1;c++)rec(colors.concat([c]),Math.max(k,c))
 }
 rec([],0);
 const both=[...valid].filter(m=>valid.has(m^((1<<edges.length)-1)));
 local.push({x,edges,valid:valid.size,both});
}
return {names,dep,triples,local}
}
function classify(D,counts){
const {local,triples}=D; const assignments=[];
function go(i,a) {
 counts[i]++;
 if(i===local.length){assignments.push(a);return}
 const {edges,both}=local[i];
 outer:for(const m of both) {
  const z=a.slice();
  for(let j=0;j<edges.length;j++){
   const idx=edges[j][2],b=(m>>j)&1;if(z[idx]!==undefined&&z[idx]!==b)continue outer;
   z[idx]=b
  }
  go(i+1,z)
 }
}
go(0,[]);
return assignments
}
// Independent local check. For each of 2^18 choices of a colour on the incident
// triples, adjacent vertices must have distinct open neighbourhoods, and any
// two nonisolated nonadjacent vertices must have identical neighbourhoods.
function auditLocal(D){
  for(const {x,edges,both} of D.local){
    const uv=edges.map(([a,b])=>[D.names.indexOf(a),D.names.indexOf(b)]);
    assert.equal(uv.length,18);
    const full=(1<<uv.length)-1;
    const nb=new Uint8Array(8);
    function valid(m){
      nb.fill(0);
      for(let i=0;i<uv.length;i++)if(m&(1<<i)){
        const pair=uv[i]; nb[pair[0]]|=1<<pair[1];nb[pair[1]]|=1<<pair[0];
      }
      for(let i=0;i<8;i++)if(nb[i])for(let j=0;j<i;j++)
        if(nb[j] && !(nb[i]&(1<<j)) && nb[i]!==nb[j]) return false;
      return true;
    }
    const good=new Set();
    for(let m=0;m<=full;m++) if(valid(m)&&valid(full^m))good.add(m);
    assert.deepEqual(good,new Set(both));assert.equal(good.size,34);
    console.log("contract "+x+": "+good.size+" allowed patterns (two independent tests)");
  }
}
module.exports={points,det,buildData};
if(require.main===module){
const D=buildData();
assert.equal(D.triples.length,48);
checkCoordinates(D);
auditLocal(D);
const counts=Array(9).fill(0), colourings=classify(D,counts);
console.log("compatible partial assignments including empty stage:",counts.join(" "));
const expected=new Set(["0".repeat(48),"1".repeat(48)]);
for(const x of D.names){
  const c=D.triples.map(s=>Number(s.includes(x)));
  assert.equal(c.filter(Boolean).length,18);
  expected.add(c.join("")); expected.add(c.map(x=>1-x).join(""));
}
assert.deepEqual(new Set(colourings.map(a=>a.join(""))),expected);
assert.equal(colourings.length,18);
console.log("PASS: 2 constant colourings + 8 deletion/contraction splits in both orders. No others.");
}
