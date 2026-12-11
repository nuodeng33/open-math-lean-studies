"use strict";

// Local Hessians and global row enclosures for one certified q slab.
// The Python driver supplies the moving-root and tangent bounds.
const assert=require("node:assert/strict");
const {point,around,within,add,sub,mul,div,square,sqrt}=require("./verify_four_line_global_localization.cjs");
const zero=point(0), one=point(1), two=point(2), four=point(4);
const fixture=JSON.parse(require("node:fs").readFileSync(process.argv[2],"utf8"));
const activationPolynomial=fixture.activationPolynomial===true;
const q=around(...fixture.activationRange);
const A=around(...fixture.target), K=around(...fixture.tangent);
const mean=div(q,point(2)),variance=sub(div(q,point(3)),square(mean));
const means=[mean,sub(one,mean)];
function pow(x,n){let z=one;for(let i=0;i<n;i++)z=mul(z,x);return z;}
const weights=Array.from({length:4},(_,d)=>mul(pow(q,d),pow(sub(one,q),3-d)));
const qc=around(...fixture.activationCenterBracket);
const qrad=point(Math.max(...sub(q,qc).map(Math.abs)));
const Ac=around(...fixture.targetCenter),Kc=around(...fixture.tangentCenter);
const Ad=around(...fixture.targetDerivative),Kd=around(...fixture.tangentDerivative);
const w0=Array.from({length:4},(_,d)=>mul(pow(qc,d),pow(sub(one,qc),3-d)));
const qminus=sub(one,q);
const wd=Array.from({length:4},(_,d)=>{
   const l=d?mul(point(d),mul(pow(q,d-1),pow(qminus,3-d))):zero;
   const r=d<3?mul(point(3-d),mul(pow(q,d),pow(qminus,2-d))):zero;
   return sub(l,r);
});
const scale=(x,c)=>mul(x,point(c));
const maxabs=x=>Math.max(Math.abs(x[0]),Math.abs(x[1]));
const ps=u=>{const a=scale(square(u),4);return div(sub(a,one),add(a,one));};
const ps1=u=>div(scale(u,16),square(add(one,scale(square(u),4))));
const ps2=u=>{const w=square(u), x=add(one,scale(w,4));return div(scale(sub(one,scale(w,12)),16),mul(square(x),x));};
const rowEfficiency=fixture.rowEfficiency===true;
const tiedAnchorRows=fixture.tiedAnchorRows;
const tiedChamber=tiedAnchorRows?.chamber;
if(tiedAnchorRows){
   assert(rowEfficiency&&fixture.nonnegativeOffset&&fixture.localBoxes.length===0&&!fixture.weightedBridge);
   assert(tiedAnchorRows.bins.length>0&&tiedAnchorRows.bins.every(([lo,hi,slack])=>
      Number.isSafeInteger(lo)&&Number.isSafeInteger(hi)&&Number.isSafeInteger(slack)&&0<=lo&&lo<hi&&hi<=100));
}
const efficiencyDen=(u,v)=>add(one,add(square(u),square(v)));
const potential=rowEfficiency
    ?(u,v)=>sub(div(one,efficiencyDen(u,v)),div(two,point(3)))
    :(u,v)=>add(ps(u),ps(v));
const potentialDerivative=rowEfficiency
    ?(u,v)=>div(scale(u,-2),square(efficiencyDen(u,v)))
    :u=>ps1(u);
const efficiencyHessianOwn=(u,v)=>div(sub(scale(square(u),8),scale(efficiencyDen(u,v),2)),pow(efficiencyDen(u,v),3));
const efficiencyHessianCross=(u,v)=>div(scale(mul(u,v),8),pow(efficiencyDen(u,v),3));
const CUBE=Array.from({length:8},(_,f)=>Array.from({length:8},(_,m)=>m).filter(m=>(m&f)==m));
const counts=Array.from({length:8},(_,f)=>(f&1)+((f>>1)&1)+((f>>2)&1));
const choose=[[1],[1,1],[1,2,1],[1,3,3,1]];
// Exact coefficients of q^d(1-q)^(3-d), centered at qc.
const weightCoefficient=activationPolynomial?Array.from({length:4},(_,n)=>Array.from({length:4},(_,d)=>{
   let result=zero;
   for(let i=0;i<=d;i++){
      const j=n-i;
      if(j<0||j>3-d)continue;
      result=add(result,scale(mul(pow(qc,d-i),pow(sub(one,qc),3-d-j)),
         choose[d][i]*choose[3-d][j]*(j%2?-1:1)));
   }
   return result;
})):null;
function activationPolynomialLower(Tcenter,Tq,Hgroup,Cgroup){
   const coefficients=group=>weightCoefficient.map(row=>row.reduce((sum,c,i)=>add(sum,mul(c,group[i])),zero));
   const H=coefficients(Hgroup),C=coefficients(Cgroup);
   let result=sub(mul(Tcenter,H[0]),square(C[0]));
   let rad=one;
   for(let k=1;k<=6;k++){
      rad=mul(rad,qrad);
      let coefficient=add(k<4?mul(Tcenter,H[k]):zero,k<=4?mul(Tq,H[k-1]):zero);
      for(let j=Math.max(0,k-3);j<=Math.min(k,3);j++)coefficient=sub(coefficient,mul(C[j],C[k-j]));
      result=sub(result,mul(rad,point(maxabs(coefficient))));
   }
   return result;
}
const referenceCurve=fixture.weightedBridge?.coefficients.map(poly=>poly.map(c=>around(...c)));
const bridgeWeighted=fixture.weightedBridge?.weightedAnisotropy ?? true;
const referenceCurveRadius=referenceCurve&&around(fixture.weightedBridge.activationRadius,fixture.weightedBridge.activationRadius);
const qRadiusPowers=referenceCurve&&Array.from({length:4},(_,i)=>pow(referenceCurveRadius,i));
function convolution(a,b){
   const prod=Array(a.length+b.length-1).fill(zero);
   for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)
      prod[i+j]=add(prod[i+j],mul(a[i],b[j]));
   return prod;
}
const unitRange=poly=>poly.slice(1).reduce((range,c,i)=>add(range,
   i%2 ? [Math.min(0,c[0]),Math.max(0,c[1])] : [-maxabs(c),maxabs(c)]),poly[0]);
function correlatedActivationLower(P,shape,Hgroup,Cgroup){
   const [den, anum, knum]=referenceCurve;
   const coefficients=group=>weightCoefficient.map((row,i)=>mul(qRadiusPowers[i],
      row.reduce((sum,c,j)=>add(sum,mul(c,group[j])),zero)));
   const H=coefficients(Hgroup),C=coefficients(Cgroup);
   const B0=mul(anisotropyCenter,shape), B1=mul(mul(anisotropySlope,referenceCurveRadius),shape);
   const Kerror=mul(around(fixture.weightedBridge.biasError,fixture.weightedBridge.biasError),point(maxabs(P)));
   const coeff=Array.from({length:Math.max(anum.length,knum.length,den.length+1)},(_,i)=>
      add(add(anum[i]??zero,mul(P,knum[i]??zero)),
         add(mul(sub(B0,Kerror),den[i]??zero),mul(B1,den[i-1]??zero))));
   const lhs=convolution(coeff,H),rhs=convolution(den,convolution(C,C));
   const numerator=Array.from({length:Math.max(lhs.length,rhs.length)},(_,i)=>
      sub(lhs[i]??zero,rhs[i]??zero));
   let enclosure=unitRange(numerator);
   if(numerator[2][0]>0){
      const quadraticLower=sub(numerator[0],div(square(numerator[1]),scale(numerator[2],4)));
      const tail=unitRange([zero,zero,zero,...numerator.slice(3)]);
      enclosure=[Math.max(enclosure[0],add(quadraticLower,tail)[0]),enclosure[1]];
   }
   return div(enclosure,unitRange(den));
}

// Each partner has its atom at zero (p=0) or one (p=1), with both
// continuous components uniform. Return H,C and their midpoint derivatives.
function moments(U,V,B,pA,pB,centeredGradient=false) {
   let H=zero,C=zero,h=[zero,zero,zero],c=[zero,zero,zero],H0=zero,C0=zero,HQ=zero,CQ=zero;
   const Hgroup=[zero,zero,zero,zero],Cgroup=[zero,zero,zero,zero];
   const hc=[zero,zero,zero], ccenter=[zero,zero,zero];
   const hq=[zero,zero,zero], cq=[zero,zero,zero];
   for(let f=0;f<8;f++){
     const target=(f&4)!==0, hasU=(f&1)!==0,hasV=(f&2)!==0;
     const d=counts[f], n=d+2;
     const denominator=scale(mul(hasU?U:one,hasV?V:one),[1,3,12,60][d]);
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
     const Hs=div(N,denominator);
     if(activationPolynomial)Hgroup[d]=add(Hgroup[d],Hs);
     H=add(H,mul(weights[d],Hs));
     H0=add(H0,mul(w0[d],Hs));
     HQ=add(HQ,mul(wd[d],Hs));
     for(let j=0;j<3;j++){
       const part=div(sub(NG[j],mul(N,inv[j])),denominator);
       h[j]=add(h[j],mul(weights[d],part));
       if(centeredGradient){
          hc[j]=add(hc[j],mul(w0[d],part));
          hq[j]=add(hq[j],mul(wd[d],part));
       }
     }
     if(target){
       const cc=sub(NX,N),Cs=div(cc,scale(denominator,2));
       if(activationPolynomial)Cgroup[d]=add(Cgroup[d],Cs);
       C=add(C,mul(weights[d],Cs));
       C0=add(C0,mul(w0[d],Cs));
       CQ=add(CQ,mul(wd[d],Cs));
       for(let j=0;j<3;j++){
         const part=div(sub(sub(NXG[j],NG[j]),mul(cc,inv[j])),scale(denominator,2));
         c[j]=add(c[j],mul(weights[d],part));
         if(centeredGradient){
            ccenter[j]=add(ccenter[j],mul(w0[d],part));
            cq[j]=add(cq[j],mul(wd[d],part));
         }
       }
     }
   }
   H[0]=Math.max(0,H[0]);C[0]=Math.max(0,C[0]);
   return [H,C,h,c,H0,C0,HQ,CQ,Hgroup,Cgroup,hc,ccenter,hq,cq];
}
const T0=rowEfficiency?sub(A,div(mul(two,K),point(3))):add(A,scale(K,2));
const anisotropy=fixture.anisotropyRange?around(...fixture.anisotropyRange)
   :fixture.anisotropy?around(fixture.anisotropy,fixture.anisotropy):null;
const anisotropyPenalty=fixture.anisotropyPenalty??1;
const anisotropyCenter=fixture.anisotropyCenter===undefined?anisotropy
   :around(fixture.anisotropyCenter,fixture.anisotropyCenter);
const anisotropySlope=fixture.anisotropySlope?around(fixture.anisotropySlope,fixture.anisotropySlope):zero;
function efficiencyScaledQuadratic(u,v,p,N,n1,n2,n11,n12,degree){
   const f=pow(p,degree),fNext=mul(f,p),fSecond=mul(fNext,p);
   const linearScale=-2*degree,quadraticScale=4*degree*(degree+1);
   const f1=scale(mul(u,fNext),linearScale),f2=scale(mul(v,fNext),linearScale);
   const own=x=>add(scale(fNext,linearScale),scale(mul(square(x),fSecond),quadraticScale));
   return {value:mul(N,f),
      grad:[add(mul(n1,f),mul(N,f1)),add(mul(n2,f),mul(N,f2)),zero],
      hess:[add(add(mul(n11,f),scale(mul(n1,f1),2)),mul(N,own(u))),
            add(add(mul(n12,f),add(mul(n1,f2),mul(n2,f1))),
                scale(mul(N,mul(mul(u,v),fSecond)),quadraticScale)),
            add(add(mul(n11,f),scale(mul(n2,f2),2)),mul(N,own(v)))]};
}
function anisotropyTaylor(u,v){
   const k=around(anisotropyPenalty,anisotropyPenalty);
   const m=sub(add(u,v),one),d=sub(u,v),p=div(one,efficiencyDen(u,v));
   const n1=scale(sub(d,mul(k,m)),2),n2=scale(sub(scale(d,-1),mul(k,m)),2);
   if(!fixture.weightedAnisotropy){
      return efficiencyScaledQuadratic(u,v,p,sub(square(d),mul(k,square(m))),n1,n2,
         scale(sub(one,k),2),scale(add(one,k),-2),2);
   }
   const imbalance=efficiencyScaledQuadratic(u,v,p,square(d),scale(d,2),scale(d,-2),two,point(-2),4);
   const center=efficiencyScaledQuadratic(u,v,p,square(m),scale(m,2),scale(m,2),two,two,2);
   const combined=(x,y)=>sub(scale(x,9/4),mul(k,y));
   return {value:combined(imbalance.value,center.value),
      grad:imbalance.grad.map((x,i)=>combined(x,center.grad[i])),
      hess:imbalance.hess.map((x,i)=>combined(x,center.hess[i]))};
}
function anisotropyCorrection(u,v){
   if(fixture.weightedAnisotropy){
      const p2=div(one,square(efficiencyDen(u,v)));
      const imbalance=scale(mul(p2,square(sub(u,v))),9/4);
      const k=around(anisotropyPenalty,anisotropyPenalty);
      return mul(mul(anisotropy,p2),sub(imbalance,mul(k,square(sub(add(u,v),one)))));
   }
   const product=mul(sub(scale(u,2),one),sub(scale(v,2),one));
   const centerWeight=sub(one,around(anisotropyPenalty,anisotropyPenalty));
   const factor=sub(product,mul(centerWeight,square(sub(add(u,v),one))));
   return div(mul(scale(anisotropy,-1),factor),square(efficiencyDen(u,v)));
}
if(!fixture.nonnegativeOffset){
   assert(sub(T0,anisotropy??zero)[0]>div(mul(sub(one,point(.8125**3)),q),point(3))[1]);
}
function restrictEfficiency(ratios,efficiencyRange){
   const efficiency=div(one,efficiencyDen(...ratios));
   if(!efficiencyRange)return efficiency;
   return [Math.max(efficiency[0],efficiencyRange[0]),Math.min(efficiency[1],efficiencyRange[1])];
}

const cappedBalance=fixture.weightedBridge?.cappedBalance;
const efficiencyCap=cappedBalance&&around(cappedBalance.cap,cappedBalance.cap);
const capWidth=cappedBalance&&around(cappedBalance.width,cappedBalance.width);
const cappedAmplitude=cappedBalance&&around(...cappedBalance.amplitude);
const positivePart=x=>x.map(v=>Math.max(0,v));

function cappedBalanceTerms(u,v){
   const p=div(one,efficiencyDen(u,v));
   if(p[0]>efficiencyCap[1])return null;
   p[1]=Math.min(p[1],efficiencyCap[1]);
   const start=sub(one,capWidth);
   const peakRadius=sub(efficiencyCap,start);
   const rampCenter=sub(one,scale(efficiencyCap,.5));
   const ramp=add(point(.5),scale(sub(rampCenter,p),cappedBalance.rampSlope));
   const debt1=ramp.map(x=>Math.min(1,Math.max(0,x)));
   const debt2=square(div(positivePart(sub(scale(capWidth,3),p)),capWidth)).map(x=>Math.min(1,x));
   const credit=square(div(positivePart(sub(p,start)),peakRadius));
   return {p, correction:mul(cappedAmplitude,sub(credit,add(debt1,debt2)))};
}

function reject(box,pA,pB,shift,efficiencyRange,donorSlope=zero){
   const [UI,VI,BI]=box;
   if(cappedBalance){
      const terms=cappedBalanceTerms(UI,VI);
      if(!terms)return true;
      shift=add(shift,point(terms.correction[0]));
   }
   const perfectBonus=fixture.weightedBridge?.perfectBonus;
   const bonusCutoff=fixture.weightedBridge?.perfectBonusCutoff;
   if(perfectBonus>0){
      assert(rowEfficiency && fixture.weightedAnisotropy && anisotropy && donorSlope===zero && !efficiencyRange);
      assert(bonusCutoff===undefined?perfectBonus<=2.5:bonusCutoff===400&&perfectBonus===3);
      // Use a constant lower bound on the nonnegative bonus over the box.
      // The existing spatial and activation remainders are then unchanged.
      const efficiency=div(one,efficiencyDen(UI,VI));
      const offset=(bonusCutoff===undefined?sub(scale(efficiency,3),two):
         sub(one,scale(sub(one,efficiency),bonusCutoff))).map(x=>Math.max(0,x));
      const factor=div(around(perfectBonus,perfectBonus),point(81));
      const bonus=mul(mul(factor,anisotropy),bonusCutoff===undefined?pow(offset,8):square(offset));
      shift=add(shift,point(Math.max(0,bonus[0])));
   }
   const balanced=fixture.weightedBridge?.balancedEfficiency;
   if(balanced){
      assert(rowEfficiency && fixture.weightedAnisotropy && bonusCutoff===undefined && donorSlope===zero && !efficiencyRange);
      const p=div(one,efficiencyDen(UI,VI));
      const rho=around(balanced.width,balanced.width);
      const rampTop=around(balanced.rampTop,balanced.rampTop);
      const rampWidth=around(balanced.rampWidth,balanced.rampWidth);
      const p0=sub(one,rho), low=scale(rho,3);
      if(p[0]<Math.max(rampTop[1],low[1]) || p[1]>p0[0]){
         // A boxwise constant lower enclosure preserves the Taylor remainder.
         const positivePart=z=>z.map(x=>Math.max(0,x));
         const capped=z=>z.map(x=>Math.min(1,x));
         const credit=square(div(positivePart(sub(p,p0)),rho));
         const debt1=capped(positivePart(div(sub(rampTop,p),rampWidth)));
         const debt2=capped(square(div(positivePart(sub(low,p)),rho)));
         const correction=mul(around(...balanced.amplitude),sub(credit,add(debt1,debt2)));
         shift=add(shift,point(correction[0]));
      }
   }
   const rowSlope=donorSlope===zero?K:sub(K,donorSlope);
   const centerRowSlope=donorSlope===zero?Kc:sub(Kc,donorSlope);
   if(donorSlope!==zero)shift=sub(shift,div(scale(donorSlope,2),point(3)));
   if(efficiencyRange){
      const p=restrictEfficiency([UI,VI],efficiencyRange);
      if(p[0]>p[1])return true;
   }
   const correction=anisotropy?anisotropyCorrection(UI,VI):zero;
   const useAnisotropyTaylor=anisotropy&&pA===0&&pB===0&&
       UI[0]>=.4&&UI[1]<=.6&&VI[0]>=.4&&VI[1]<=.6;
   if(anisotropy&&!useAnisotropyTaylor)shift=add(shift,point(correction[0]));
   if(BI[0]>=add(UI,VI)[1])return true; // affine checked separately
   const T=add(add(add(A,mul(rowSlope,potential(UI,VI))),shift),useAnisotropyTaylor?correction:zero);
   if(rowEfficiency && T[0]>div(q,point(3))[1])return true;
   if(BI[1]<0 && T[0]>div(mul(sub(one,mul(square(point(BI[1])),point(-BI[1]))),q),point(3))[1])return true;
   const center=box.map(z=>point((z[0]+z[1])*.5));
   const radii=box.map((z,i)=>point(sub(z,center[i]).reduce((a,b)=>Math.max(a,Math.abs(b)),0)));
   const [U,V,B]=center;
   const centeredGradient=referenceCurve&&useAnisotropyTaylor&&radii.every(x=>x[1]<.012);
   const [H,C,h,c,H0,C0,HQ,CQ,Hgroup,Cgroup,hc,cc,hq,cq]=moments(U,V,B,pA,pB,centeredGradient);
   const P=potential(U,V);
   let Tmid=add(add(A,mul(rowSlope,P)),shift);
   let Tcenter=add(add(Ac,mul(centerRowSlope,P)),shift), Tq=add(Ad,mul(Kd,P));
   // Preserve the cancellation at the center activation before bounding
   // the change in TH-C^2 using its activation derivative.
   const t=[mul(rowSlope,potentialDerivative(U,V)),mul(rowSlope,potentialDerivative(V,U)),zero];
   const shapeCenter=useAnisotropyTaylor?anisotropyTaylor(U,V):null;
   if(shapeCenter){
      const shape=shapeCenter;
      Tmid=add(Tmid,mul(anisotropy,shape.value));
      Tcenter=add(Tcenter,mul(anisotropyCenter,shape.value));
      Tq=add(Tq,mul(anisotropySlope,shape.value));
      for(let j=0;j<2;j++)t[j]=add(t[j],mul(anisotropy,shape.grad[j]));
   }
   const mid0=sub(mul(Tcenter,H0),square(C0));
   const mder=sub(add(mul(Tq,H),mul(Tmid,HQ)),scale(mul(C,CQ),2));
   const initial=sub(mid0,scale(qrad,maxabs(mder)));
   const grad=t.map((g,i)=>sub(add(mul(g,H),mul(Tmid,h[i])),scale(mul(C,c[i]),2)));
   if(centeredGradient){
      const derivatives=[potentialDerivative(U,V),potentialDerivative(V,U),zero];
      const shapeGradient=shapeCenter.grad;
      const dt0=derivatives.map((d,i)=>add(mul(Kc,d),mul(anisotropyCenter,shapeGradient[i])));
      const dtq=derivatives.map((d,i)=>add(mul(Kd,d),mul(anisotropySlope,shapeGradient[i])));
      for(let j=0;j<3;j++){
         const g0=sub(add(mul(dt0[j],H0),mul(Tcenter,hc[j])),scale(mul(C0,cc[j]),2));
         const gq=sub(add(add(mul(dtq[j],H),mul(t[j],HQ)),add(mul(Tq,h[j]),mul(Tmid,hq[j]))),
            scale(add(mul(CQ,c[j]),mul(C,cq[j])),2));
         const improved=add(g0,mul(gq,sub(q,qc)));
         grad[j]=[Math.max(grad[j][0],improved[0]),Math.min(grad[j][1],improved[1])];
         assert(grad[j][0]<=grad[j][1]);
      }
   }
   const D=vec=>vec.reduce((x,v,i)=>add(x,scale(radii[i],maxabs(v))),zero);
   const gradientCost=D(grad);
   if(referenceCurve&&mid0[1]<=gradientCost[0])return false;
   let lower1=sub(initial,gradientCost), usedPolynomial=false;
   const smallBox=r=>activationPolynomial&&r.every(x=>x[1]<.012);
   let usedCorrelated=false;
   if(lower1[0]<=0){
      if(!smallBox(radii))return false;
      lower1=sub(activationPolynomialLower(Tcenter,Tq,Hgroup,Cgroup),gradientCost);
      usedPolynomial=true;
      if(lower1[0]<=0){
         if(!referenceCurve||!useAnisotropyTaylor)return false;
         lower1=sub(correlatedActivationLower(P,shapeCenter.value,Hgroup,Cgroup),gradientCost);
         usedCorrelated=true;
         if(lower1[0]<=0)return false;
      }
   }
   const dr=add(add(radii[2],mul(radii[0],means[pA])),mul(radii[1],means[pB]));
   const e2=add(square(dr),mul(variance,add(square(radii[0]),square(radii[1]))));
   const C2=mul(e2,mean);
   // H is convex. C has the global Taylor remainder bounded by C2.
   const hessianRemainder = rowEfficiency
       ? add(add(scale(square(radii[0]),maxabs(efficiencyHessianOwn(UI,VI))),
                 scale(square(radii[1]),maxabs(efficiencyHessianOwn(VI,UI)))),
             scale(mul(radii[0],radii[1]),2*maxabs(efficiencyHessianCross(UI,VI))))
       : add(scale(square(radii[0]),maxabs(ps2(UI))),scale(square(radii[1]),maxabs(ps2(VI))));
   let E2=scale(mul(point(maxabs(rowSlope)),hessianRemainder),.5);
   if(useAnisotropyTaylor){
      const [own,cross,other]=anisotropyTaylor(UI,VI).hess;
      const diag=add(scale(square(radii[0]),maxabs(own)),scale(square(radii[1]),maxabs(other)));
      const mixed=scale(mul(radii[0],radii[1]),2*maxabs(cross));
      E2=add(E2,scale(mul(point(maxabs(anisotropy)),add(diag,mixed)),.5));
   }
   const penalty=add(add(mul(E2,H),mul(add(D(t),E2),D(h))),add(scale(mul(C,C2),2),square(add(D(c),C2))));
   if(lower1[0]>penalty[1])return true;
   if(!smallBox(radii))return false;
   if(!usedPolynomial&&
       sub(activationPolynomialLower(Tcenter,Tq,Hgroup,Cgroup),gradientCost)[0]>penalty[1])return true;
   if(!usedCorrelated&&referenceCurve&&useAnisotropyTaylor)
       return sub(correlatedActivationLower(P,shapeCenter.value,Hgroup,Cgroup),gradientCost)[0]>penalty[1];
   return false;
}
function affineQuadraticPositive(){
   const centerMeanSq=square(div(qc,two));
   const qDelta=sub(q,qc);
   const twoCenterOverThree=div(scale(qc,2),point(3));
   const twoThirds=div(two,point(3));
   const h0=add(sub(sub(scale(Ac,3),centerMeanSq),twoCenterOverThree),
      mul(sub(sub(scale(Ad,3),mean),twoThirds),qDelta));
   const h1=add(sub(sub(add(scale(Ac,5),scale(Kc,6)),scale(centerMeanSq,3)),twoCenterOverThree),
      mul(sub(sub(add(scale(Ad,5),scale(Kd,6)),scale(mean,3)),twoThirds),qDelta));
   const h2=add(sub(add(scale(Ac,2),scale(Kc,4)),scale(centerMeanSq,2)),
      mul(sub(add(scale(Ad,2),scale(Kd,4)),q),qDelta));
   return h2[0]>0 && sub(h0,div(square(h1),scale(h2,4)))[0]>0;
}

function verifyAffine(ratios,shift,efficiencyRange,maxSquared,donorSlope=zero){
   if(cappedBalance){
      assert(referenceCurve && fixture.integratedLocal && rowEfficiency && fixture.weightedAnisotropy);
      assert(shift[0]===0 && shift[1]===0 && !efficiencyRange && !maxSquared && donorSlope===zero);
      assert(cappedBalance.cap===.987 && cappedBalance.width===.05 && cappedBalance.rampSlope===8);
      assert(fixture.activationRange[0]>=.6025 && fixture.activationRange[1]<=.605);
      assert(fixture.weightedBridge.perfectBonus===2.5 && !fixture.weightedBridge.balancedEfficiency);
      const dq=sub(q,qc);
      const varianceC=sub(div(qc,point(3)),square(scale(qc,.5)));
      const intercept=add(sub(sub(Ac,scale(div(Kc,point(3)),2)),square(scale(qc,.5))),
           mul(sub(sub(Ad,scale(div(Kd,point(3)),2)),mean),dq));
      const slope=add(sub(Kc,varianceC),mul(add(sub(Kd,div(one,point(3))),mean),dq));
      const bonusFactor=mul(div(point(2.5),point(81)),anisotropy);
      const pending=[ratios];
      let count=0;
      while(pending.length){
         const box=pending.pop();
         count++;
         const terms=cappedBalanceTerms(...box);
         if(!terms)continue;
         const bonus=mul(bonusFactor,pow(positivePart(sub(scale(terms.p,3),two)),8));
         const margin=add(add(intercept,mul(slope,terms.p)),
            add(add(anisotropyCorrection(...box),bonus),terms.correction));
         if(margin[0]<=0)split(pending,box,[1,1]);
      }
      console.log("capped weighted affine: "+count+" boxes");
      return;
   }
   if(referenceCurve){
      // The Python bridge proof certifies the unshifted affine bound.
      assert(fixture.integratedLocal && rowEfficiency && fixture.weightedAnisotropy===bridgeWeighted);
      assert(shift[0]===0 && shift[1]===0 && !efficiencyRange && !maxSquared && donorSlope===zero);
      console.log(bridgeWeighted?"weighted bridge affine comparison certified":"moving bridge affine comparison certified");
      return;
   }
   if(rowEfficiency){
      const centerMeanSquare=square(div(qc,two)),third=div(one,point(3));
      const twoThirds=scale(third,2);
      const activationShift=sub(q,qc);
      const centerGap=sub(sub(Ac,mul(twoThirds,Kc)),centerMeanSquare);
      const gapDerivative=sub(sub(Ad,mul(twoThirds,Kd)),mean);
      const interceptGap=add(add(centerGap,mul(gapDerivative,activationShift)),shift);
      const centerRowSlope=donorSlope===zero?Kc:sub(Kc,donorSlope);
      const centerSlopeGap=sub(centerRowSlope,sub(mul(qc,third),centerMeanSquare));
      const slopeGapDerivative=add(sub(Kd,third),mean);
      const slopeGap=add(centerSlopeGap,mul(slopeGapDerivative,activationShift));
      const p=restrictEfficiency(ratios,efficiencyRange);
      if(maxSquared)p[0]=Math.max(p[0],div(one,add(one,maxSquared))[0]);
      if(p[0]>p[1])return;
      if(anisotropy){
         // The anisotropic factor is bounded by both 1 and 2p.
         const low=[p[0],Math.min(p[1],.5)],high=[Math.max(p[0],.5),p[1]];
         const goodLow=p[0]>.5 || add(interceptGap,mul(sub(slopeGap,scale(anisotropy,2)),low))[0]>0;
         const goodHigh=p[1]<.5 || add(sub(interceptGap,anisotropy),mul(slopeGap,high))[0]>0;
         if(!goodLow||!goodHigh){
            const pending=[ratios];
            while(pending.length){
               const box=pending.pop();
               const ownEfficiency=restrictEfficiency(box,efficiencyRange);
               const margin=add(add(interceptGap,mul(slopeGap,ownEfficiency)),anisotropyCorrection(...box));
               if(margin[0]<=0)split(pending,box,[1,1]);
            }
         }
      }else {
         const margin=add(interceptGap,mul(slopeGap,p));
         if(margin[0]<=0 && fixture.asymmetricDonors){
            // For fixed activation the affine gap is linear in efficiency.
            // Keep the centered activation variation in one expression.
            const centerMean=div(qc,two);
            const centerVariance=sub(mul(qc,third),centerMeanSquare);
            for(const endpoint of p){
               const efficiency=point(endpoint),relative=sub(efficiency,twoThirds);
               const center=add(sub(add(sub(Ac,centerMeanSquare),mul(Kc,relative)),
                  mul(add(centerVariance,donorSlope),efficiency)),shift);
               const derivative=sub(add(Ad,mul(Kd,relative)),add(centerMean,
                  mul(sub(third,centerMean),efficiency)));
               const remainder=scale(mul(sub(one,efficiency),square(activationShift)),.25);
               assert(sub(add(center,mul(derivative,activationShift)),remainder)[0]>0,
                      "geometric donor affine endpoint bound");
            }
         }else assert(margin[0]>0,"affine efficiency bound");
      }
      console.log("affine efficiency bound certified");
      return;
   }
   // Equal off magnitudes maximize the sum of the reciprocal potentials
   // at fixed u²+v². Since K is negative they give the smallest tangent.
   if(affineQuadraticPositive()){
      console.log("reciprocal affine quadratic certified");
      return;
   }
   let stk=[[...range]];let n=0;
   while(stk.length){
      const [U,V]=stk.pop();n++;
      const T=add(A,mul(K,add(ps(U),ps(V))));
      const tmp=add(square(mean),div(variance,add(add(one,square(U)),square(V))));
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
const ratioSpan=around(...fixture.ratios);
if(rowEfficiency)ratioSpan[0]=0;
const range=[ratioSpan,ratioSpan];
function localBoxBounds(box,round){
   const bounds=box.map(span=>round(...span));
   if(fixture.extendOwnHinge && box[2][0]===0)bounds[2][0]=0;
   return bounds;
}
const locals=fixture.localBoxes.map(box=>localBoxBounds(box,within));
const biasTilt=fixture.localBiasTilt?around(fixture.localBiasTilt,fixture.localBiasTilt):null;
const integratedLocal=fixture.integratedLocal;
const integratedBox=integratedLocal?.box.map(span=>within(...span));
const integratedBeta=integratedLocal&&around(...integratedLocal.betaBracket);
const integratedBiasTilt=fixture.weightedBridge?.biasTilt;
const integratedTilt=integratedBiasTilt===undefined?null:around(integratedBiasTilt,integratedBiasTilt);

function encloses(box,coordinates){
   return coordinates.every((x,i)=>x[0]>=box[i][0]&&x[1]<=box[i][1]);
}

function inLocalBox(box){
   const [u,v,b]=box;
   if(integratedLocal){
      const x=scale(sub(u,v),.5), y=scale(sub(add(u,v),one),.5);
      return encloses(integratedBox,[x,y,sub(sub(b,integratedBeta),integratedTilt?mul(integratedTilt,y):y)]);
   }
   const coordinates=biasTilt?[u,v,sub(b,mul(biasTilt,sub(add(u,v),one)))]:box;
   return locals.some(local=>encloses(local,coordinates));
}

function positiveDefinite3(mat){
   const d0=mat[0][0];
   if(d0[0]<=0)return false;
   const d1=sub(mat[1][1],div(square(mat[0][1]),d0));
   if(d1[0]<=0)return false;
   const l=sub(mat[1][2],div(mul(mat[0][1],mat[0][2]),d0));
   const d2=sub(sub(mat[2][2],div(square(mat[0][2]),d0)),div(square(l),d1));
   return d2[0]>0;
}

function polynomialEvaluator(box,origin){
   const powers=[...box,q].map((axis,i)=>[one,sub(axis,origin[i])]);
   const power=(i,k)=>{
      const list=powers[i];
      if(!list[k])list[k]=k%2===0?square(power(i,k/2)):mul(power(i,k-1),list[1]);
      return list[k];
   };
   return poly=>{
      let total=zero;
      for(const [exponents,c] of poly){
         let term=c;
         for(let i=0;i<4;i++)if(exponents[i])term=mul(term,power(i,exponents[i]));
         total=add(total,term);
      }
      return total;
   };
}

function verifyClearedLocal(){
   const origin0=fixture.localReference.map(x=>around(x,x));
   const localBias=fixture.localBoxes[0][2];
   const origin=activationPolynomial?
      [origin0[0],origin0[1],point((localBias[0]+localBias[1])/2),qc]:origin0;
   const binomial=(n,k)=>{
      let answer=1;
      for(let j=1;j<=k;j++)answer=answer*(n-j+1)/j;
      return answer;
   };
   const shiftTable=delta=>{
      const table=[];
      return exponent=>{
         if(!table[exponent])table[exponent]=Array.from({length:exponent+1},(_,i)=>
            scale(pow(delta,exponent-i),binomial(exponent,i)));
         return table[exponent];
      };
   };
   const shiftBias=shiftTable(sub(origin[2],origin0[2]));
   const shiftQ=shiftTable(sub(origin[3],origin0[3]));
   const constants=activationPolynomial?[Ac,Kc,point(-1)]:[A,K,point(-1)];
   const slopes=[Ad,Kd];
   const data={};
   for(const [key,forms] of Object.entries(fixture.localModel)){
      const coefficients=new Map();
      const accumulate=(powers,value)=>{
         const k=powers.join(",");
         if(!coefficients.has(k))coefficients.set(k,[powers,zero]);
         const pair=coefficients.get(k);
         pair[1]=add(pair[1],value);
      };
      for(let j=0;j<3;j++)for(const [e0,e1,e2,e3,c] of forms[j]){
         const coefficient=around(c,c), pure=mul(constants[j],coefficient);
         if(!activationPolynomial){
            accumulate([e0,e1,e2,e3],pure);
            continue;
         }
         const slope=j<2?mul(slopes[j],coefficient):zero;
         for(const [m,cb] of shiftBias(e2).entries())for(const [n,cq] of shiftQ(e3).entries()){
            const weight=mul(cb,cq);
            accumulate([e0,e1,m,n],mul(pure,weight));
            if(j<2)accumulate([e0,e1,m,n+1],mul(slope,weight));
         }
      }
      data[key]=[...coefficients.values()];
   }
   const stack=fixture.localBoxes.map(box=>localBoxBounds(box,around));
   if(fixture.extendOwnHinge){
      // Outside the own-input endpoint the lower polynomial underestimates H
      // and overestimates C, so a positive tangent preserves the lower bound.
      assert(!fixture.crossHinge && !rowEfficiency && !biasTilt);
      for(const [u,v,b] of stack){
         assert(b[0]>=0 && b[1]<Math.min(u[0],v[0]),"partner moments must stay in the lower chamber");
         assert(add(A,mul(K,potential(u,v)))[0]>0,"own-hinge extension requires a positive row tangent");
      }
   }
   let count=0;
   while(stack.length){
      const box=stack.pop();
      assert(++count<20000,"local cleared Hessian budget");
      const evaluate=polynomialEvaluator(box,origin);
      const [u,v,b]=box;
      const prefixes=[];
      if(fixture.crossHinge){
         // In overlapping boxes, certify every possible hinge sign.
         const hinge=(x,y)=>biasTilt ? add(sub(b,point(.5)),add(
               mul(sub(biasTilt,one),sub(x,point(.5))),mul(biasTilt,sub(y,point(.5))))) : sub(b,x);
         const hu=hinge(u,v), hv=hinge(v,u);
         for(const a of [0,1])for(const d of [0,1]){
            if(a?hu[1]<0:hu[0]>0)continue;
            if(d?hv[1]<0:hv[0]>0)continue;
            prefixes.push(`${a}:${d}:`);
         }
      }else{
         prefixes.push("");
      }
      const certified=prefixes.every(prefix=>{
         const matrix=Array.from({length:3},()=>Array(3));
         for(let i=0;i<3;i++)for(let j=i;j<3;j++){
            matrix[i][j]=matrix[j][i]=evaluate(data[`${prefix}${i}:${j}`]);
         }
         return positiveDefinite3(matrix);
      });
      if(!certified)split(stack,box,[1,1,1]);
   }
   console.log(String(count)+" local cleared Hessian boxes");
}

function verifyLocal(){
   const origin=fixture.localReference.map(x=>around(x,x));
   const data=Object.fromEntries(Object.entries(fixture.localModel).map(
      ([key,ratio])=>[key,ratio.map(poly=>poly.map(([i,j,k,l,c])=>[[i,j,k,l],around(c,c)]))]
   ));
   const signedDiv=(n,d)=>d[0]>0?div(n,d):div(scale(n,-1),scale(d,-1));
   const stack=fixture.localBoxes.map(box=>box.map(interval=>around(...interval)));let count=0;
   while(stack.length){
      const box=stack.pop();count++;
      assert(count<20000,"local q slab Hessian budget");
      const evaluate=polynomialEvaluator(box,origin);
      const value=(tag,d,i,j)=>{
          const [n,dn]=data[[tag,d,i,j].join(":")];
          return signedDiv(evaluate(n),evaluate(dn));
      };
      const [u,v]=box;
      const T=add(A,mul(K,add(ps(u),ps(v))));
      const TD=[mul(K,ps1(u)),mul(K,ps1(v)),zero];
      const TDD=[mul(K,ps2(u)),mul(K,ps2(v)),zero];
      const H=value("H",0,0,0),C=value("C",0,0,0);
      const Hd=[0,1,2].map(i=>value("H",1,i,0)),Cd=[0,1,2].map(i=>value("C",1,i,0));
      const mat=Array.from({length:3},()=>Array(3));
      for(let i=0;i<3;i++)for(let j=i;j<3;j++){
         const d2=(i===j?mul(TDD[i],H):zero);
         const cross=add(mul(TD[i],Hd[j]),mul(TD[j],Hd[i]));
         const gain=scale(add(mul(Cd[i],Cd[j]),mul(C,value("C",2,i,j))),2);
         mat[i][j]=mat[j][i]=sub(add(add(d2,cross),mul(T,value("H",2,i,j))),gain);
      }
      if(!positiveDefinite3(mat))split(stack,box,[1,1,1]);
   }
   console.log(String(count)+" local Hessian boxes");
}

if(integratedLocal){
    // The Python driver verifies the integrated row margin before supplying the box.
    assert(rowEfficiency && fixture.weightedAnisotropy===bridgeWeighted && locals.length===0);
    console.log(bridgeWeighted?"weighted integrated local box":"integrated local box");
}else if(fixture.scaledLocal){
    // The Python driver proves a common scaled Hessian and bounds the moving reference.
    assert(fixture.extendOwnHinge && !rowEfficiency && !biasTilt);
    console.log("scaled local Hessian certified");
}else if(fixture.polynomialLocal){
    verifyClearedLocal();
}else{
    verifyLocal();
}
function tieredExteriorComparisons(tiers){
   const high=ratioSpan[1];
   const ordinary={ratios:range,shift:zero,local:true};
   const normal=[0,Math.min(high,around(tiers[0][0],tiers[0][0])[1])];
   const comparisons=[{ratios:[normal,normal],shift:zero,local:true}];
   if(high<=around(tiers[0][0],tiers[0][0])[0])return [ordinary];
   for(const [i,[ratio,slack]] of tiers.entries()){
      const cutoff=around(ratio,ratio), epsilon=around(slack,slack);
      const next=i+1<tiers.length ? Math.min(high,around(tiers[i+1][0],tiers[i+1][0])[1]) : high;
      if(next<cutoff[0]) continue;
      const wide=[0,next], large=[cutoff[0],next];
      comparisons.push({ratios:[large,wide],shift:epsilon},{ratios:[wide,large],shift:epsilon});
      if(fixture.rankDeficitDonors){
         const cap=fixture.rankDeficitDonors[i];
         const donor=[0,around(cap,cap)[1]];
         const maxSquared=fixture.rankDeficitDonorDisks?square(around(cap,cap)):null;
         comparisons.push({ratios:[donor,donor],shift:scale(epsilon,-1),maxSquared});
         continue;
      }
      // The tied length ordering permits a distinct donor with the other ratio at most two.
      const small=[0,div(one,cutoff)[1]], donor=[0,2];
      comparisons.push({ratios:[small,donor],shift:scale(epsilon,-1)},{ratios:[donor,small],shift:scale(epsilon,-1)});
   }
   if(fixture.rankDeficitDonors)return comparisons;
   if(fixture.pairedTierDonors){
      const donors=tiers.map(([ratio,slack])=>({
         limits:[0,div(one,around(ratio,ratio))[1]], slack:around(slack,slack)
      }));
      // When two rows draw slack, the largest sees both reciprocal cutoffs.
      for(const a of donors)for(const b of donors){
         comparisons.push({ratios:[a.limits,b.limits],shift:scale(add(a.slack,b.slack),-1)});
      }
   }else{
      const smallest=[0,div(one,around(tiers[0][0],tiers[0][0]))[1]];
      const maximum=Math.max(...tiers.map(([,slack])=>slack));
      comparisons.push({ratios:[smallest,smallest],shift:scale(around(maximum,maximum),-2)});
   }
   return comparisons;
}
function nonnegativeRoot(x){
   // Pad the squared input, where absolute interval roundoff stays bounded
   // even when the root is near zero, and verify by squaring the endpoints.
   const padding=2**-44;
   const candidateLo=Math.sqrt(Math.max(0,x[0]-padding));
   const candidateHi=Math.sqrt(Math.max(0,x[1])+padding);
   const [lo,hi]=around(candidateLo,candidateHi);
   assert(lo<=0||square(point(lo))[1]<=x[0]);
   assert(square(point(hi))[0]>=Math.max(0,x[1]));
   return [Math.max(0,lo),hi];
}
function donorContrast(p,geometry){
   const {cutoff,deficit,badRoot,errorRoot}=geometry;
   const high=point(p[1]);
   const donorRoot=nonnegativeRoot(sub(sub(one,high),deficit));
   const otherRoot=nonnegativeRoot(sub(add(add(high,cutoff),deficit),one));
   const contrast=sub(badRoot,otherRoot).map(x=>Math.max(0,x));
   const ideal=div(mul(donorRoot,contrast),add(high,deficit));
   return Math.max(0,sub(ideal,div(errorRoot,point(p[0])))[0]);
}
function mergedEfficiencyDeficitComparisons(){
   const tiers=fixture.efficiencyDeficitDomains;
   // An efficiency floor bounds the sum of squared ratios and their sum.
   const domain=(efficiencyRange,shift,local=false)=>{
      if(efficiencyRange[0]<=0)return {ratios:range,shift,local,efficiencyRange};
      const pFloor=point(efficiencyRange[0]);
      const squaredRadius=div(sub(one,pFloor),pFloor);
      const upperRoot=x=>x[1]<=1/64?1/8:sqrt(x)[1];
      const bounded=[0,Math.min(ratioSpan[1],upperRoot(squaredRadius))];
      return {ratios:[bounded,bounded],shift,local,efficiencyRange,biasCap:upperRoot(scale(squaredRadius,2))};
   };
   const comparisons=[domain(around(tiers[0][0],1),zero,true)];
   const donors=[];
   const reserve=(floor,slack)=>{
      const lower=around(floor,floor)[0];
      if(lower<=1)donors.push([lower,slack[1]]);
   };
   for(const [i,[cutoff,slack,donorFloor]] of tiers.entries()){
      const next=i+1<tiers.length?tiers[i+1][0]:0;
      const epsilon=around(slack,slack);
      comparisons.push(domain(around(next,cutoff),epsilon));
      if(fixture.asymmetricDonors)continue;
      if(fixture.efficiencySplitDonors){
         const [halfFloor,fullFloor]=fixture.efficiencySplitDonors[i];
         reserve(halfFloor,scale(epsilon,.5));
         reserve(fullFloor,epsilon);
      }else reserve(donorFloor,epsilon);
   }
   for(const [floor,slack] of fixture.efficiencyPairDonors??[])reserve(floor,around(slack,slack));
   if(fixture.asymmetricDonors){
      for(const [floor,slack] of fixture.asymmetricDonors.full)reserve(floor,around(slack,slack));
      for(const [lower,upper,slack,difference,slope,intercept,m,d,step,remaining] of fixture.asymmetricDonors.half){
         const tilted=slope!=null;
         const shift=tilted?around(intercept,intercept):scale(around(slack,slack),-1);
         let shapeGeometry;
         if(m!==undefined){
            const cutoff=around(m,m), deficit=around(d,d);
            shapeGeometry={cutoff,deficit,badRoot:nonnegativeRoot(sub(sub(one,cutoff),deficit)),
                errorRoot:nonnegativeRoot(scale(deficit,2))};
            if(step!==undefined){
               assert(tilted&&step>0&&Number.isSafeInteger(remaining)&&remaining>=1);
               shapeGeometry.rotation={
                  midDeficit:sub(deficit,scale(around(step,step),.5)),
                  midScale:sub(one,div(one,point(2*remaining))),
               };
            }
         }
         comparisons.push({...domain(around(lower,upper),shift),shapeGeometry,
             minimumDifference:around(difference,difference)[0],
             donorSlope:tilted?around(slope,slope):zero,geometryDonor:true});
      }
   }
   donors.sort((a,b)=>a[0]-b[0]);
   let strongest=0;
   for(const [i,[floor,slack]] of donors.entries()){
      strongest=Math.max(strongest,slack);
      const next=i+1<donors.length?donors[i+1][0]:1;
      if(next>floor)comparisons.push({...domain([floor,next],point(-strongest)),geometryDonor:true});
   }
   return comparisons;
}
function exteriorComparisons(){
   if(tiedAnchorRows)return tiedAnchorRows.bins.map(([lo,hi,slack])=>{
      const efficiencyRange=[div(point(lo),point(100))[0],div(point(hi),point(100))[1]];
      const pFloor=point(efficiencyRange[0]);
      const radius=pFloor[0]<=0?ratioSpan[1]:Math.min(ratioSpan[1],
         nonnegativeRoot(div(sub(one,pFloor),pFloor))[1]);
      return {ratios:[[0,radius],[0,radius]],efficiencyRange,shift:div(point(slack),point(1000000))};
   });
   if(fixture.mergeEfficiencyDonors)return mergedEfficiencyDeficitComparisons();
   if(fixture.efficiencyDeficitDomains){
      const tiers=fixture.efficiencyDeficitDomains;
      const comparisons=[{ratios:range,shift:zero,local:true,efficiencyRange:around(tiers[0][0],1)}];
      for(const [i,[cutoff,slack,donorFloor]] of tiers.entries()){
         const next=i+1<tiers.length?tiers[i+1][0]:0;
         const epsilon=around(slack,slack);
         comparisons.push({ratios:range,shift:epsilon,efficiencyRange:around(next,cutoff)});
         if(fixture.efficiencySplitDonors){
            const [halfFloor,fullFloor]=fixture.efficiencySplitDonors[i];
            comparisons.push({ratios:range,shift:scale(epsilon,-.5),efficiencyRange:around(halfFloor,1)},
                 {ratios:range,shift:scale(epsilon,-1),efficiencyRange:around(fullFloor,1)});
         }else{
            comparisons.push({ratios:range,shift:scale(epsilon,-1),efficiencyRange:around(donorFloor,1)});
         }
      }
      for(const [floor,slack] of fixture.efficiencyPairDonors??[]){
         comparisons.push({ratios:range,shift:scale(around(slack,slack),-1),efficiencyRange:around(floor,1)});
      }
      for(const [cap,slack] of fixture.fourLineEfficiencyDonors??[]){
         const first=sqrt(div(around(cap,cap),two))[1];
         comparisons.push({ratios:[[0,first],[0,sqrt(point(.5))[1]]],shift:scale(around(slack,slack),-1),
            fourLineCredit:true});
      }
      return comparisons;
   }
   if(fixture.efficiencyTiers)return tieredExteriorComparisons(fixture.efficiencyTiers);
   const ordinary={ratios:range,shift:zero,local:true};
   if(!fixture.efficiencyBalance)return [ordinary];
   const [cut,slack]=fixture.efficiencyBalance;
   const cutoff=around(cut,cut), eps=around(slack,slack);
   const high=ratioSpan[1];
   if(high<=cutoff[0])return [ordinary];
   const normal=[0,Math.min(high,cutoff[1])];
   const large=[cutoff[0],high];
   const small=[0,div(one,cutoff)[1]];
   return [
     {ratios:[normal,normal],shift:zero,local:true},
     {ratios:[large,ratioSpan],shift:eps},
     {ratios:[ratioSpan,large],shift:eps},
     {ratios:[small,normal],shift:scale(eps,-1)},
     {ratios:[normal,small],shift:scale(eps,-1)},
     {ratios:[small,small],shift:scale(eps,-2)},
   ];
}
function fourLineDeficitCredit(u,v){
   const a=scale(square(u),2),x=scale(square(v),2);
   const deficit=div(square(sub(a,x)),mul(mul(add(a,one),add(x,one)),add(add(a,x),two)));
   return point(mul(K,deficit)[0]);
}

function excludesWeakProjectedPartner(U,V,p,cutoff,deficit){
   // Apply the more expensive geometric bound only on narrow relevant boxes.
   if(cutoff[1]<.15||cutoff[0]>.58||p[0]<.69||p[1]>.94||
      Math.max(U[1]-U[0],V[1]-V[0])>1/512)return false;
   const d=point(deficit[1]);
   const pp=point(p[1]), complement=sub(one,pp);
   const r=point(div(d,complement)[1]);
   const angularCutoff=div(point(p[0]),add(one,point(p[0])));
   if(r[0]<=0||r[1]>=Math.min(.5,angularCutoff[0]))return false;
   const small=point(Math.min(U[1],V[1])), large=point(Math.max(U[1],V[1]));
   const root=nonnegativeRoot(complement);
   const A=div(mul(pp,large),root);
   const B=mul(small,nonnegativeRoot(div(pp,complement)));
   const c=sub(sub(square(B),square(A)),complement);
   const ab=mul(A,B), angle=nonnegativeRoot(mul(r,sub(one,r)));
   if(angle[0]<=0)return false;
   const derivative=add(c,div(mul(ab,sub(one,scale(r,2))),angle));
   // The concave upper envelope reaches its maximum at r if its derivative
   // there is nonnegative. Otherwise discard the negative residual charge.
   const bound=derivative[0]>=0 ?
      add(d,add(add(square(A),mul(c,r)),scale(mul(ab,angle),2))) :
      add(d,square(add(A,mul(B,nonnegativeRoot(r)))));
   return bound[1]<sub(one,cutoff)[0];
}

const allComparisons=exteriorComparisons();
const geometricDonors=fixture.asymmetricDonors?allComparisons.filter(region=>region.geometryDonor):[];
const plainComparisons=fixture.asymmetricDonors?allComparisons.filter(region=>!region.geometryDonor):allComparisons;

// Cover the union of donor regions once per sign pattern. On each box,
// overcharge each active credit at its local efficiency upper endpoint.
function checkGeometryDonors(regions){
   if(!regions.length)return;
   for(const {ratios,shift,efficiencyRange,donorSlope} of regions)verifyAffine(ratios,shift,efficiencyRange,undefined,donorSlope);
   const ratios=[0,Math.max(...regions.map(x=>x.ratios[0][1]))];
   const biasLower=fixture.nonnegativeOffset?0:-.8125;
   const bias=[biasLower,Math.max(...regions.map(x=>x.biasCap??2*ratios[1]))];
   for(const [pA,pB] of [[0,0],[0,1],[1,1]]){
      const work=[[[ratios,ratios,bias],regions]];
      let count=0;
      while(work.length){
         const [box,inherited]=work.pop(); count++;
         const [U,V,B]=box;
         if(pA===pB&&U[0]>V[1])continue;
         if(pA||pB){
            const plus=add(pA?U:zero,pB?V:zero);
            const bneg=sub(B,mul(sub(one,q),plus)), floor=sub(add(U,V),one);
            if(bneg[0]>=floor[1])continue;
            const centeredBound=(flipped,other)=>sub(add(bneg,point(.5)),add(mul(mean,flipped),other));
            if((!pA||centeredBound(U,V)[0]>=0)&&(!pB||centeredBound(V,U)[0]>=0))continue;
         }
         const boxEfficiency=restrictEfficiency([U,V]);
         const difference=maxabs(sub(U,V));
         const relevant=[];
         let pmin=Infinity,pmax=-Infinity,targetShift=Infinity;
         for(const donor of inherited){
            const {efficiencyRange,biasCap,minimumDifference,donorSlope,shift,shapeGeometry}=donor;
            if((minimumDifference??0)>difference||B[0]>(biasCap??Infinity))continue;
            const candidate=[Math.max(boxEfficiency[0],efficiencyRange[0]),Math.min(boxEfficiency[1],efficiencyRange[1])];
            if(candidate[0]>candidate[1])continue;
            if(shapeGeometry&&donorContrast(candidate,shapeGeometry)>difference)continue;
            let rowShift=donorSlope?sub(shift,mul(donorSlope,candidate))[0]:shift[0];
            if(shapeGeometry?.rotation){
               const {cutoff,deficit,rotation}=shapeGeometry;
               if(excludesWeakProjectedPartner(U,V,candidate,cutoff,deficit))continue;
               if(excludesWeakProjectedPartner(U,V,candidate,cutoff,rotation.midDeficit))
                  rowShift=mul(point(rowShift),rotation.midScale)[0];
            }
            pmin=Math.min(pmin,candidate[0]);
            pmax=Math.max(pmax,candidate[1]);
            targetShift=Math.min(targetShift,rowShift);
            relevant.push(donor);
         }
         if(!relevant.length||reject(box,pA,pB,point(targetShift),[pmin,pmax]))continue;
         const children=[];
         split(children,box,[1,1,2]);
         for(const child of children)work.push([child,relevant]);
      }
      console.log(`asymmetric donor union, partner atoms ${pA},${pB}: ${count} boxes`);
   }
}
// In the all-negative upper chamber, the only two clipping monomials
// are positive-part powers of (1-mean)(u+v)-centeredBias divided by uv.
// For a fixed squared radius both increase when the off coefficients are
// equalized, under the derivative signs checked here.
function upperChamberEqualizes(box){
   const [u,v,b]=box;
   if(Math.min(u[0],v[0])<=0||b[0]<Math.max(u[1],v[1]))return false;
   const sum=add(u,v), squaredRadius=add(square(u),square(v));
   const alpha=sub(b,mul(mean,sum)), slope=sub(one,mean);
   if(alpha[0]<0)return false;
   const equalSumSquaredUpper=scale(squaredRadius,2)[1];
   if(equalSumSquaredUpper>1/64){
      const equalSumUpper=sqrt(point(equalSumSquaredUpper))[1];
      const tail=sub(mul(slope,point(equalSumUpper)),alpha);
      if(tail[1]>1)return false;
   }
   for(const degree of [4,5]){
      const shape=sub(scale(square(sum),degree-2),scale(squaredRadius,degree));
      if(add(mul(slope,shape),scale(mul(sum,alpha),2))[0]<0)return false;
   }
   return true;
}
function stationaryRowChamber([U,V,B],pA,pB){
   const offSum=add(U,V), sparsity=sub(one,q), flipped=add(pA?U:zero,pB?V:zero);
   const raw=sub(B,mul(sparsity,flipped));
   const alpha=sub(raw,mul(mean,offSum));
   const threshold=sub(offSum,raw);
   if(alpha[0]<=0||threshold[1]>=div(point(tiedChamber.threshold[0]),point(tiedChamber.threshold[1]))[0])return false;
   if(threshold[1]<=0)return true;
   const t=point(threshold[1]);
   // Partner reflection makes their atoms sit at one. Use the monotone
   // corner and drop a tiny coefficient to avoid cancellation in its quotient.
   const u=U[0]>.00001?point(U[0]):zero, v=V[0]>.00001?point(V[0]):zero;
   const tail=(x,n)=>pow(x.map(y=>Math.max(0,y)),n);
   const uniform=(x,c,n)=>c[0]===0?tail(x,n):div(sub(tail(x,n+1),tail(sub(x,c),n+1)),scale(c,n+1));
   const moment=n=>{
      const tu=sub(t,u), tv=sub(t,v), tuv=sub(tu,v);
      const both=u[0]===0?uniform(t,v,n):v[0]===0?uniform(t,u,n):
         div(add(sub(sub(tail(t,n+2),tail(tu,n+2)),tail(tv,n+2)),tail(tuv,n+2)),scale(mul(u,v),(n+1)*(n+2)));
      const oneAtom=add(uniform(tu,v,n),uniform(tv,u,n));
      return add(add(mul(square(q),both),mul(mul(q,sparsity),oneAtom)),mul(square(sparsity),tail(tuv,n)));
   };
   const biasRatio=add(scale(mul(q,moment(2)),.5),mul(sparsity,moment(1)));
   return biasRatio[1]<div(point(tiedChamber.biasRatio[0]),point(tiedChamber.biasRatio[1]))[0];
}
function verifyEqualOff(ratios,bias,shift,efficiencyRange,local){
   const radius=[0,Math.min(ratios[0][1],ratios[1][1])];
   const stack=[[radius,bias]];
   let count=0;
   while(stack.length){
      const [r,b]=stack.pop(); count++;
      const same=[r,r,b];
      if(local&&inLocalBox(same))continue;
      if(reject(same,0,0,shift,efficiencyRange))continue;
      split(stack,[r,b],[1,2]);
   }
   console.log(`equal-off comparison: ${count} boxes`);
}
for(const {ratios,shift,local,efficiencyRange,maxSquared,fourLineCredit,biasCap,minimumDifference,donorSlope} of plainComparisons){
   if(!tiedChamber)verifyAffine(ratios,shift,efficiencyRange,maxSquared,donorSlope);
   const atomPatterns=fourLineCredit?[[0,0],[0,1],[1,0],[1,1]]:[[0,0],[0,1],[1,1]];
   for(const [pA,pB] of atomPatterns){
      // Below zero the profiled gain is nondecreasing for every reflected pattern.
      const biasLower=fixture.nonnegativeOffset?0:-.8125;
      const biasRange=around(biasLower,Math.min(biasCap??Infinity,add(ratios[0],ratios[1])[1]));
      if(fixture.nonnegativeOffset)biasRange[0]=0;
      const equalOff=!tiedChamber&&(fixture.asymmetricDonors||tiedAnchorRows)&&pA===0&&pB===0&&!minimumDifference&&!fourLineCredit&&!maxSquared;
      if(equalOff)verifyEqualOff(ratios,biasRange,shift,efficiencyRange,local);
      const stack=[[...ratios,biasRange]];
      let count=0;
      while(stack.length){
         const box=stack.pop(); count++;
         if(tiedChamber&&stationaryRowChamber(box,pA,pB))continue;
         if(minimumDifference>0&&maxabs(sub(box[0],box[1]))<minimumDifference)continue;
         if(maxSquared && add(square(box[0]),square(box[1]))[0]>maxSquared[1])continue;
         if(!fourLineCredit&&pA===pB&&box[0][0]>box[1][1])continue;
         if(local&&pA===0&&pB===0&&inLocalBox(box))continue;
         if(equalOff&&upperChamberEqualizes(box))continue;
         if(pA||pB){
            const [U,V,B]=box, plus=add(pA?U:zero,pB?V:zero);
            const bneg=sub(B,mul(sub(one,q),plus)), floor=sub(add(U,V),one);
            if(bneg[0]>=floor[1])continue;
            const centeredBound=(flipped,other)=>sub(add(bneg,point(.5)),add(mul(mean,flipped),other));
            if((!pA||centeredBound(U,V)[0]>=0)&&(!pB||centeredBound(V,U)[0]>=0))continue;
         }
         const creditedShift=fourLineCredit?add(shift,fourLineDeficitCredit(box[0],box[1])):shift;
         if(reject(box,pA,pB,creditedShift,efficiencyRange,donorSlope))continue;
         split(stack,box,[1,1,2]);
      }
      console.log(`middle first cap, partner atoms ${pA},${pB}: ${count} boxes`);
   }
}

checkGeometryDonors(geometricDonors);
