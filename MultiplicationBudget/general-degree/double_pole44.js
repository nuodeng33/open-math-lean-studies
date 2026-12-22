"use strict";
// Node, no dependencies. Each coefficient belongs to F_p[e]/e^2.
// Polynomials in X are truncated only above degree 44.
const p = 1009, n = 45;
const mod = x => (x%p+p)%p;
const zero = () => Array(n).fill(0);
const e = (i,d=0) => {
  const q = [zero(),zero()];
  q[d][i]=1;
  return q;
};
function sum(...P) {
  const r = [zero(),zero()];
  for(const q of P) for(let j=0;j<=1;j++) for(let i=0;i<n;i++)
    r[j][i]=mod(r[j][i]+q[j][i]);
  return r;
}
function mul2(a,b) {
  const r=[zero(),zero()];
  for(let i=0;i<n;i++) for(let j=0;i+j<n;j++){
    r[0][i+j]=mod(r[0][i+j]+a[0][i]*b[0][j]);
    r[1][i+j]=mod(r[1][i+j]+a[1][i]*b[0][j]+a[0][i]*b[1][j]);
  }
  return r;
}
const mul=(...P)=>P.reduce(mul2);
const scale=(k,a)=>a.map(c=>c.map(t=>mod(k*t)));
const dot=(a,b)=>sum(...b.map((v,i)=>mul(a[i],v)));
const data=[
 -7,-4,11,3,-9,7,2,-1,
 -2,-1,2,7, -9,0,11, 1,
 -7,10,6,4,4,6, 10,-7,1,11,0,-9,
 -2,1,3, 4,-7,1, 3,1,
 0,0,0
];
const rows=[3,...Array.from({length:38},(_,i)=>i+5)];
function output(col){
  const z=data.map((t,i)=>sum(scale(t,e(0)),scale(+(col===i),e(0,1))));
  const H=sum(e(8),dot(z.slice(2),[6,5,4,3,2,1].map(i=>e(i))));
  const L=sum(e(4),dot(z,[e(2),e(1)])), T=mul(H,L);
  const U=[H,e(4),e(2),e(1)], V=[T,...U,e(0)];
  const M=sum(T,dot(z.slice(8),U)), R=sum(H,dot(z.slice(12),U.slice(1)));
  const A=dot(z.slice(28),U.slice(0,3)), B=dot(z.slice(31),U.slice(0,3));
  const [k,u,v]=z.slice(36);
  const C=sum(mul(A,A),mul(k,B,B)), J=mul(A,B);
  const P=sum(mul(M,M),mul(k,R,R),scale(-2,mul(e(1),A)),scale(-1,mul(u,C)),
              scale(-2,mul(k,v,J)));
  const Q=sum(mul(M,R),scale(-1,mul(e(1),B)),scale(-1,mul(u,J)),
              scale(-505,mul(v,C)));
  const F=sum(P,mul(z[15],Q),dot(z.slice(16),V)), G=sum(Q,dot(z.slice(22),V));
  return sum(mul(F,G),mul(z[34],T),mul(z[35],H));
}
function eliminate(input){
  const n=input.length;
  const B=input.map((v,i)=>[...v,...input.map((_,j)=>+(i===j))]);
  let det=1;
  for(let i=0;i<n;i++){
    const t=B.findIndex((v,j)=>j>=i && v[i]!==0);
    if(t<0) throw Error("singular");
    if(i!==t){ [B[i],B[t]]=[B[t],B[i]]; det=-det; }
    const a=B[i][i];
    det=mod(det*a);
    let d=1;
    while(mod(d*a)!==1) d++;
    B[i]=B[i].map(x=>mod(x*d));
    for(let j=0;j<n;j++) if(j!==i) {
      const a=B[j][i]; B[j]=B[j].map((x,l)=>mod(x-a*B[i][l]));
    }
  }
  return {det, inverse:B.map(row=>row.slice(n))};
}
const z=data.map((_,i)=>output(i));
const high=[42,41,39].map(i=>z[0][0][i]);
const {det,inverse}=eliminate(rows.map(i=>z.map(q=>q[1][i])));
const minor=inverse.slice(-3).map(row=>row.slice(0,3));
const d=eliminate(minor).det;
console.log({high,det,minor,minorDet:d});
if(det!==156 || d!==794 || minor[0][0]!==349 ||
   high[1]!==0 || high[2]!==821) throw Error("replay mismatch");
