"use strict";
// Exact finite arithmetic checks for 593, 601, 602. No imports.
function check(p,msg){if(!p)throw Error(msg);}
const seq=n=>Array.from({length:n},(_,i)=>i);
const pts=seq(16);
const sum=a=>a.reduce((x,y)=>x+y,0);
const parity=n=>((0x6996>>n)&1);
const affine=seq(32).map(k=>sum(pts.map(i=>((k>>4)^parity(i&k))<<i)));
const canonical=n=>Math.min(...affine.map(y=>n^y));
const nrm=x=>sum(x.map(t=>t*t));
let grams=[];
for(let r=-4;r<=4;r++)for(let a=-2;a<=2;a++)
for(let u=-1;u<=1;u++)for(let z=-2;z<=2;z++)
for(let d=-1;d<=2;d++){
 const b=u+3*z-7*a;
 if((d-b+7*a)%3)continue;
 const s=r-(d-b+7*a)/3;
 const v=8*(u*u+z*z-a*b+r*s)+d*d;
 if(v<=12)grams.push([v,d,r,a,b,u,z,s]);
}
const counts=n=>grams.filter(x=>x[0]===n).length;
check(counts(0)===1&&counts(8)===6&&counts(9)===8&&counts(12)===6
 &&grams.length===21,"invariant short vectors");
check(grams.filter(x=>x[0]===12).every(x=>x[5]%2),"non-even order four projection");
const dict=new Map();let pairs=0;
for(let h=1;h<16;h++){
 const H=pts.map(i=>1-parity(h&i));
 for(let a=1;a<16;a++)if(H[a]){
  pairs++;
  const C=pts.map(i=>4*(i===0||i===a)-H[i]); // twice D
  check(nrm(C)===24&&sum(C)===0&&pts.every(i=>C[i]===C[i^a]),"fixed D");
  const Walsh=pts.map(j=>sum(C.map((v,i)=>v*(1-2*parity(i&j)))));
  check(Walsh.filter(x=>x===8).length===6&&Walsh.filter(x=>x===0).length===10,"Walsh");
  // For L in N, enumerate 2L with affine parity and norm at most 6.
  let least=25;
  for(const mask of affine){
   let costs=new Map([[0,0]]);
   for(let i=0;i<16;i++){
    const next=new Map();
    for(const [total,v]of costs){
     for(let p=-4+((mask>>i)&1);p<=4;p+=2){
      const q=v+(2*p-C[i])**2;
      if(q<=24 && q<(next.get(total+p)??25))next.set(total+p,q);
     }
    }
    costs=next;
   }
   least=Math.min(least,costs.get(0)??25);
  }
  check(least===24,"least coset length");
  for(const M of [0,2,4,6,8]){
   const cap=M===4?64:M%4?112:128; // squared norm of 8*(2L_N-D)
   let all=0;
   const options=C.map(v=>seq(9).map(i=>[i-4,(8*(i-4)-M/2-4*v)**2]).filter(([p,v])=>v<=cap));
   const low=[...options.map(row=>Math.min(...row.map(x=>x[1]))),0];
   for(let j=15;j>=0;j--)low[j]+=low[j+1];
   function walk(i,total,q,xor,mask){
    if(q+low[i]>cap)return;
    if(i===16){
     if(total!==M||xor!==0)return;
     all++;
     if(M===0||M===8){
      const key=M+"/"+canonical(mask);
      if(!dict.has(key))dict.set(key,new Set());
      dict.get(key).add(h);
     }
     if(M===4)check(mask===0,"order four projection is divisible by two");
     return;
    }
    for(const [p,v] of options[i])
     walk(i+1,total+p,q+v,(p&1)?xor^i:xor,mask|((p&1)<<i));
   }
   walk(0,0,0,0,0);
   check(all===(M===4?1:M%4?0:14),"residual words for M="+M);
  }
 }
}
check(pairs===105&&dict.size===70&&[...dict.values()].every(x=>x.size===3),"bad classes");
check(90*90===25*324&&2*51-100===2,"rank and mixed coefficient");
console.log("PASS",grams.length,"short vectors,",pairs,"fixed choices,",dict.size,"residual classes, each excludes 3 of 15 hyperplanes.");
