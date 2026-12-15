// Run with node focal.mjs. Modular minors, then exact dyadic mixed rows.
import assert from "node:assert/strict";
const p=65521;
function mod(x) {
  if (!Number.isSafeInteger(x)) throw Error("inexact input to modular reduction");
  return ((x%p)+p)%p
}
function inv(a) {
  a=mod(a);
  if (!a) throw Error("singular");
  let y=1;
  for(let n=p-2;n;n>>=1,a=mod(a*a)) if(n&1)y=mod(y*a);
  return y;
}
function det(A) {
  let B=A.map(r=>r.slice()),d=1;
  for(let i=0;i<B.length;i++) {
    let j=i;
    while(j<B.length&&!B[j][i])j++;
    if(j===B.length)return 0;
    if(i!==j){[B[i],B[j]]=[B[j],B[i]];d=-d}
    d=mod(d*B[i][i]);
    let v=inv(B[i][i]);
    for(let k=i+1;k<B.length;k++){
      let z=mod(v*B[k][i]);
      for(let l=i;l<B.length;l++) B[k][l]=mod(B[k][l]-z*B[i][l]);
    }
  }
  return d;
}
const list=(n,f)=>Array.from({length:n},(_,i)=>f(i));
const slot=[8,6,5,3], high=[...list(22,i=>30-i),7];
// F0,F1,F2 from AE §3, then Q0,Q1 from AE §4. In Q0 and Q1 the
// slots (a,b,L,K) store (N6,b,N5,N3) and (N6,A,N5,N3), respectively.
function evalA(F,V) {
  let M=[...V.slice(0,15),0,1];
  let x=M[14],y=M[13],z=M[11];
  let [q,j,a,b,n4,n2,n1,lam,L,K,s]=V.slice(15);
  let d=mod(x-a),f=mod(y-b),g=mod(z-a*f-b*d),mu=mod(M[12]-a*d);
  let H6=mod(M[10]-b*f-d*mu),H5=mod(M[9]-a*g-f*mu);
  let H3=mod(M[7]-g*mu-a*H5-b*H6);
  let A=mod(x-2*a),B=mod(y-2*b),C=mod(z-2*a*y-2*b*x+6*a*b);
  let u=F===0?0:L, w=F===1?0:(F===0?L:K), D=F===2?0:K;
  let r=mod(D+(y-3*b)*u+(x-3*a)*w);
  let N=[0,n1,n2,mod(q*H3+j*C+r),n4,mod(q*H5+j*B+w),mod(q*H6+j*A+u),mod(q*g),j,mod(q*f),mod(q*d),0,q];
  let dir=F===2?[1,A,B,C]:[0,u,w,r];
  if(F===3){
    N=[0,n1,n2,K,n4,L,a,mod(q*(2*b-y)),j,0,-q];
    dir=[0,1,0,mod(y-4*b)];
  }
  if(F===4){
    N=[0,n1,n2,K,n4,L,a,-q*y,j,0,-q];
    dir=[1,b,y,mod(y*b+mod(j*y-L)*inv(q))];
  }
  function square(U,k){
    let total=0;
    for(let i=0;i<=k;i++)total+=(U[i]||0)*(U[k-i]||0);
    return total;
  }
  return [...high,...slot].map(i=>mod(square(M,i)-square(N,i)+lam*(N[i]||0)+s*(dir[slot.indexOf(i)]||0)));
}
const X=list(26,i=>mod(i*i+2*i+1));
// AD §6, alpha, beta and c charts. H here denotes L6.
function evalB(F,X){
  let [A,B,C,D,E,J,k,l,W0,L1,L2,L4,w1,w2,w3,w4,w5,w6,w7,w8,...vars]=X;
  let s=X[25];
  let chi=w1,be=w2,al=w3,e1=w4,e2=w5,G=w6,H=w7,L3=w8,L0=mod(-W0*E);
  const zeros=()=>Array(33).fill(0),poly=(m)=>Object.assign(zeros(),m);
  function plus(...v){return list(33,i=>mod(v.reduce((t,u)=>t+u[i],0)))}
  function times(v,k) {return v.map(x=>mod(x*mod(k)))}
  function mult(a,b){let z=zeros(); for(let i=0;i<=32;i++) for(let j=0;j<=32-i;j++)z[i+j]+=a[i]*b[j];return z.map(mod)}
  let W=poly({4:1,2:k,1:l,0:W0}),U=poly({4:1,2:mod(A-k),1:mod(B-l)});
  let P=zeros(),R=zeros();
  if(F===5){
    let z=w1;
    chi=mod(A*l+B*k-2*k*l);L0=w2;
    G=mod(-(B-2*l)*z); H=mod(-(A-2*k)*z); L3=mod(k*G+l*H);
    for(let i=0;i<=10;i++) P[i]=X[14+i];
    P[11]=mod(2*mod((A-2*k)*(B-2*l))*z);
  }
  let V=poly({8:1,6:A,5:B,4:C,3:chi,2:D,1:J,0:E});
  let h=mod(chi-A*l-B*k+2*k*l);
  if(F===6){L0=w2; L3=mod(al*h);G=H=0}
  let L=poly({6:H,5:G,4:L4,3:L3,2:L2,1:L1,0:L0});
  let T=plus(mult(V,W),L);
  if(F!==5){
    [0,1,2,4,8].forEach((j,i)=>{P[j]=vars[i]});
    let K=plus(V,times(mult(U,W),-1),poly({3:-h}));
    let base=times(plus(mult(V,poly({3:h})),times(mult(U,L),-1)),al);
    let E12=poly({2:e2,1:e1});
    let rhs=F===6? plus(base,times(mult(U,K),mod(al*al)),times(mult(U,U),-mod(al*al)*al),
          mult(plus(V,times(U,-al)),E12),poly({6:-w7,5:-w6,3:-w8}))
        : plus(base,mult(V,E12),times(L,-be));
    rhs=plus(rhs,times(V,-rhs[8]));
    for(let i of [3,5,6,7,9,10,11])(F===6?P:R)[i]=rhs[i];
    P=plus(P,times(plus(V,poly({8:-1})),P[8]));
  }
  let Y=plus(mult(T,mult(T,V)),mult(T,P),R,times(V,s));
  return [...high,...slot].map(i=>Y[i]);
}
// Interpolate each partial derivative at the origin of the translated line.
// For Q1 multiply by Q when the column is the Q derivative.
function jac(F,s) {
  const V=X.slice(); V[25]=s;
  let cols=list(26,i=>{
    const A=V.slice(); let W=list(27,()=>0);
    const k=F===4&&i===15?1:0;
    for(let l=0;l<=16;l++) {
      A[i]=V[i]+l;
      let ev=(F<5?evalA:evalB)(F,A).map(v=>mod(v*(k?A[i]:1)));
      const w=l===0 ? mod(-list(16,i=>inv(i+1)).reduce((x,y)=>x+y))
        : mod((l%2?1:-1)*choose(16,l)*inv(l));
      W=W.map((v,j)=>mod(v+w*ev[j]));
    }
    if(k)W=W.map((v,j)=>mod((v-evalA(F,V)[j])*inv(V[i])));
    return W;
  });
  return list(27,i=>cols.map(c=>c[i]));
}
function choose(n,k){let z=1;for(let i=1;i<=k;i++)z=z*(n+1-i)/i;return z}
for(let F=0;F<8;F++){
  const tag=["F0","F1","F2","Q0","Q1","B-alpha","B-beta","B-c"][F];
  let values=[0,1,-1,3].map(s=>{const J=jac(F,s);
    return slot.map((_,k)=>det(J.filter((r,i)=>i!==23+k)));
  });
  let polys=slot.map((_,i)=>{
    let [a,b,c]=values.map(u=>u[i]);
    return [a,mod((b-c)*inv(2)),mod((b+c-2*a)*inv(2))];
  });
  assert.deepEqual(polys.map(([a,b,c])=>mod(a+3*b+9*c)),values[3]);
  const [l8,l6,l5]=polys;
  if(F===0)assert.deepEqual(l5,[15108,0,0]);
  if(F===1)assert.deepEqual(l6,[29553,0,0]);
  if(F===3)assert.deepEqual(l6,[36681,0,0]);
  if(F===4)assert.deepEqual(l6,[0,49701,0]);
  if(F===2||F===6){
    const r=det([[...l8,0],[0,...l8],[...l6,0],[0,...l6]]);
    assert.equal(r,F===2?33777:39061);
    console.log(tag,"quadratic resultant",r);
  } else if(F===5||F===7){
    assert(polys.every(row=>row[2]===0));
    const r=det([l8.slice(0,2),l6.slice(0,2)]);
    assert.equal(r,F===5?50174:19125);
    console.log(tag,"linear resultant",r);
  } else console.log(tag, F===0 ? "L5" : "L6", F===0 ? l5 : l6);
}

let M=[...X.slice(0,15),0,1],x=M[14],y=M[13];
let [q,j,a,b,n4,n2,n1,lam,L,K]=X.slice(15);
let N=[0,n1,n2,K,n4,L,a,-q*y,j,0,-q];
let V=[]; V[12]=q;V[10]=q*x; V[9]=q*y; V[7]=mod(q*x*y+j*y-L);
const J0=jac(4,0);
// At fixed high slots y=Y29/2 is fixed. The omitted d(y) term is
// already a multiple of a high row in this determinant.
const centre=J0.slice(0,23)
  .concat([J0[25].map((h,i)=>mod(h-y*J0[23][i]))])
  .map(row=>row.slice(0,25).filter((_,i)=>i!==18));
assert.equal(det(centre),46720);
console.log("Q1 centre",det(centre));
let Z=J0.map((original,i)=>{
  const row=original.slice();
  let n=[...high,...slot][i];
  let col=mod(lam*(V[n]||0)-2*list(n+1,l=>mod((V[l]||0)*(N[n-l]||0))).reduce((u,v)=>u+v));
  row[18]=n===6?1:n===3?y:0;
  return [...row,col];
});
console.log("Q1 transverse",det(Z));
assert.equal(det(Z),45964);
{
// AD IIIb with d=1, r=0 and free sigma. Keep the constant part and
// the ordinary orders 2,3,5 as four entries (constant, odd, even, mixed).
const zeros=()=>Array(33).fill(0),poly=(m)=>Object.assign(zeros(),m)
function plus(v,u,k=1){return v.map((x,i)=>x+k*u[i])}
function mult(a,b){let z=zeros(); for(let i=0;i<=32;i++) for(let j=0;j<=32-i;j++)z[i+j]+=a[i]*b[j];return z}
function dv(a,b,n){
 let q=zeros(),r=a.slice();
 for(let i=32;i>=n;i--){q[i-n]=r[i];for(let j=0;j<=n;j++)r[i-n+j]-=q[i-n]*b[j]}
 return [q,r]
}
function div(A,B,n){
 let q=[],r=[]; [q[0],r[0]]=dv(A[0],B[0],n);
 for(let i=1;i<=3;i++){
   let d=plus(A[i],mult(q[0],B[i]),-1);
   if(i===3)d=plus(plus(d,mult(q[1],B[2]),-1),mult(q[2],B[1]),-1);
   [q[i],r[i]]=dv(d,B[0],n)
 }return [q,r]
}
function mix(M,N,w,u,v,s,k) {
 M*=24;N*=24;u*=24;v*=24;w*=576;s*=576;
 let A=M/4+u,B=N/4+v,p=(w+7*M*N)/8,tau=(2*p-M*N)/6-A*B/2;
 let a=(M-A)/2,b=(N-B)/2;
 let f=M/4-(k===2?0:u/3),g=N/4-(k===2?0:v/3);
 let T=[poly({12:1,8:1}),poly({9:b,5:g}),poly({10:a,6:f}),poly({7:tau,3:s})]
 let Y=[poly({32:1}),poly({29:N}),poly({30:M}),poly({27:p})]
 let [Q,R]=div(Y,T,12), [V,P]=div(Q,T,12);

 return [11,7,3].map(i=>((k*R[3][i]+P[3][i]-(k*R[0][8]+P[0][8])*V[3][i])/24))
}

for(let k of [2,3]){
 let cols=[[1,1,0,0,0,0],[1,0,0,0,1,0],[0,1,0,1,0,0],[0,0,1,0,0,0],[0,0,0,1,1,0],[0,0,0,0,0,1]];
 let exact=cols.map(a=>mix(...a,k));
 assert.deepEqual(exact,k===2?
   [[-4.5,-1.5,3],[0,0,0],[0,0,0],[-4,-1,3],[264,120,-48],[144,48,-96]]:
   [[-7.5,-0.75,2.25],[10,1,-3],[10,1,-3],[-6,0,2],[168,84,-28],[240,24,-72]]);
 console.log("mixed",k,exact)
}
}
