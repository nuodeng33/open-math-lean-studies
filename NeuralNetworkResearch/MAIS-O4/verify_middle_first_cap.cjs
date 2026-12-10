"use strict";

// Outward-interval part of the reciprocal row certificate.
const assert=require("node:assert/strict");
const {point,around,within,add,sub,mul,div,square}=require("./verify_four_line_global_localization.cjs");
const zero=point(0), one=point(1), two=point(2), four=point(4);
const fixture=JSON.parse(process.argv[2]);
const q=fixture.q;
assert([.25,.5,.75].includes(q));
const A=around(...fixture.target), K=around(...fixture.tangent);
const variance=sub(div(point(q),point(3)),point(q*q/4));
const scale=(x,c)=>mul(x,point(c));
const maxabs=x=>Math.max(Math.abs(x[0]),Math.abs(x[1]));
const ps=u=>{const a=scale(square(u),4);return div(sub(a,one),add(a,one));};
const ps1=u=>div(scale(u,16),square(add(one,scale(square(u),4))));
const ps2=u=>{const w=square(u), x=add(one,scale(w,4));return div(scale(sub(one,scale(w,12)),16),mul(square(x),x));};
const CUBE=Array.from({length:8},(_,f)=>Array.from({length:8},(_,m)=>m).filter(m=>(m&f)==m));
const counts=Array.from({length:8},(_,f)=>(f&1)+((f>>1)&1)+((f>>2)&1));
// Each partner has its atom at zero (p=0) or one (p=1), with both
// continuous components uniform. Return H,C and their midpoint derivatives.
function moments(U,V,B,pA,pB) {
   let H=zero,C=zero,h=[zero,zero,zero],c=[zero,zero,zero];
   for(let f=0;f<8;f++){
     const target=(f&4)!==0, hasU=(f&1)!==0,hasV=(f&2)!==0;
     const d=counts[f], n=d+2;
     const denominator=mul(mul(hasU?U:one,hasV?V:one),div(point([1,3,12,60][d]),point(q**d*(1-q)**(3-d))));
     const du=hasU?div(one,U):zero,dv=hasV?div(one,V):zero;
     const inv=[du,dv,zero];
     let N=zero,NX=zero, NG=[zero,zero,zero],NXG=[zero,zero,zero];
     for(const m of CUBE[f]){
       const au=hasU?(m&1):pA, av=hasV?((m>>1)&1):pB, ax=(m>>2)&1;
       const sign=(((d-counts[m])+(hasU?1:0)+(hasV?1:0))&1)?-1:1;
       let z=add(sub(sub(B,au?U:zero),av?V:zero),ax?one:zero);
       if(z[1]<=0)continue;
       z=[Math.max(0,z[0]),z[1]];
       let znm2=d===0?one:d===1?z:d===2?square(z):mul(square(z),z);
       let n1=scale(mul(znm2,z),n*sign);
       let ne=scale(mul(znm2,square(z)),sign);
       const n2=(ax?scale(znm2,n*(n-1)*sign):zero);
       N=add(N,ne);
       if(ax)NX=add(NX,n1);
       if(au){NG[0]=sub(NG[0],n1);if(ax)NXG[0]=sub(NXG[0],n2);}
       if(av){NG[1]=sub(NG[1],n1);if(ax)NXG[1]=sub(NXG[1],n2);}
       NG[2]=add(NG[2],n1);if(ax)NXG[2]=add(NXG[2],n2);
     }
     H=add(H,div(N,denominator));
     for(let j=0;j<3;j++)h[j]=add(h[j],div(sub(NG[j],mul(N,inv[j])),denominator));
     if(target){
       const cc=sub(NX,N);
       C=add(C,div(cc,scale(denominator,2)));
       for(let j=0;j<3;j++)c[j]=add(c[j],div(sub(sub(NXG[j],NG[j]),mul(cc,inv[j])),scale(denominator,2)));
     }
   }
   H[0]=Math.max(0,H[0]);C[0]=Math.max(0,C[0]);
   return [H,C,h,c];
}
const T0=add(A,scale(K,2));
assert(T0[0]>div(scale(sub(one,point(.75**3)),q),point(3))[1]);
function reject(box,pA,pB){
   const [UI,VI,BI]=box;
   if(BI[0]>=add(UI,VI)[1])return true; // affine checked separately
   const T=add(A,mul(K,add(ps(UI),ps(VI))));
   if(BI[1]<0 && T[0]>div(scale(sub(one,mul(square(point(BI[1])),point(-BI[1]))),q),point(3))[1])return true;
   const center=box.map(z=>point((z[0]+z[1])*.5));
   const radii=box.map((z,i)=>point(sub(z,center[i]).reduce((a,b)=>Math.max(a,Math.abs(b)),0)));
   const [U,V,B]=center;
   const [H,C,h,c]=moments(U,V,B,pA,pB);
   const Tmid=add(A,mul(K,add(ps(U),ps(V))));
   const t=[mul(K,ps1(U)),mul(K,ps1(V)),zero];
   const initial=sub(mul(Tmid,H),square(C));
   const grad=t.map((g,i)=>sub(add(mul(g,H),mul(Tmid,h[i])),scale(mul(C,c[i]),2)));
   const D=vec=>vec.reduce((x,v,i)=>add(x,scale(radii[i],maxabs(v))),zero);
   const lower1=sub(initial,D(grad));
   if(lower1[0]<=0)return false;
   const dr=add(add(radii[2],scale(radii[0],pA?1-q/2:q/2)),scale(radii[1],pB?1-q/2:q/2));
   const e2=add(square(dr),mul(variance,add(square(radii[0]),square(radii[1]))));
   const C2=scale(e2,q/2);
   // H is convex. C has the global Taylor remainder bounded by C2.
   const E2=scale(mul(point(maxabs(K)),add(scale(square(radii[0]),maxabs(ps2(UI))),scale(square(radii[1]),maxabs(ps2(VI))))),.5);
   const penalty=add(add(mul(E2,H),mul(add(D(t),E2),D(h))),add(scale(mul(C,C2),2),square(add(D(c),C2))));
   return lower1[0]>penalty[1];
}
function verifyAffine(){
   let stk=[[...range]];let n=0;
   while(stk.length){
      const [U,V]=stk.pop();n++;
      const T=add(A,mul(K,add(ps(U),ps(V))));
      const tmp=add(point(q*q/4),div(variance,add(add(one,square(U)),square(V))));
      if(T[0]>tmp[1])continue;
      split(stk,[U,V],[1,1]);
   }
   console.log(`middle first cap, affine gain: ${n} boxes`);
}
function split(stack,box,weights) {
   const widths=box.map((x,i)=>(x[1]-x[0])*weights[i]);
   const d=widths.indexOf(Math.max(...widths));
   const m=(box[d][0]+box[d][1])/2;
   if(widths[d]<2**-25)throw Error(JSON.stringify(box));
   const l=box.slice(),r=box.slice();l[d]=[box[d][0],m];r[d]=[m,box[d][1]];
   stack.push(l,r);
}
const range=[around(...fixture.ratios),around(...fixture.ratios)];
const local=fixture.localBox.map(span=>within(...span));
verifyAffine();
for(const [pA,pB] of [[0,0],[0,1],[1,1]]){
 let stack=[[...range,around(-.75,add(range[0],range[1])[1])]]; let count=0;
 while(stack.length){
    const box=stack.pop(); count++;
    if(pA===pB && box[0][0]>box[1][1])continue;
    if(pA===0&&pB===0&&box.every((x,i)=>x[0]>=local[i][0]&&x[1]<=local[i][1]))continue;
    if(reject(box,pA,pB))continue;
    split(stack,box,[1,1,2]);
 }
 console.log(`middle first cap, partner atoms ${pA},${pB}: ${count} boxes`);
}
