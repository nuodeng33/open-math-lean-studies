"use strict";

// Normalize the larger absolute off coefficient to one. The own coefficient
// and the remaining off coefficient then stay bounded even for large ratios.
const assert=require("node:assert/strict");
const {point,around,add,sub,mul,div,square}=require("./verify_four_line_global_localization.cjs");
const fixture=JSON.parse(require("node:fs").readFileSync(process.argv[2],"utf8"));
const zero=point(0),one=point(1),two=point(2),q=around(...fixture.activation);
const qc=around(...fixture.midpoint);
const tangent=around(...fixture.tangent),ordinaryConstant=around(...fixture.constant);
const midpointTangent=around(...fixture.midpointTangent),midpointConstant=around(...fixture.midpointConstant);
const tangentDerivative=around(...fixture.tangentDerivative),constantDerivative=around(...fixture.constantDerivative);
const S=sub(one,q),mean=div(q,two),mean2=square(mean);
const midpointMean2=square(div(qc,two));
const pairSlack=fixture.pairSlack?around(...fixture.pairSlack):zero;
const balanceSlack=around(...fixture.balanceSlack);
assert(tangent[0]>0&&ordinaryConstant[0]>0);
const scale=(x,c)=>mul(x,point(c));
const maxAbs=x=>Math.max(Math.abs(x[0]),Math.abs(x[1]));
const qRadius=maxAbs(sub(q,qc));
const minimumOffRatio=11863283/16777216;
assert(square(point(minimumOffRatio))[1]<.5);
const positive=x=>[Math.max(0,x[0]),Math.max(0,x[1])];
const count=Array.from({length:8},(_,m)=>(m&1)+((m>>1)&1)+((m>>2)&1));
const vertices=Array.from({length:8},(_,f)=>Array.from({length:8},(_,m)=>m).filter(m=>(m&f)===m));
const power=(x,n)=>{
    let y=one;
    for(let i=0;i<n;i++)y=mul(y,x);
    return y;
};
const weight=Array.from({length:4},(_,n)=>mul(power(q,n),power(S,3-n)));
const midpointWeight=Array.from({length:4},(_,n)=>mul(power(qc,n),power(sub(one,qc),3-n)));
const weightDerivative=Array.from({length:4},(_,n)=>{
    const active=n?scale(mul(power(q,n-1),power(S,3-n)),n):zero;
    const inactive=n<3?scale(mul(power(q,n),power(S,2-n)),3-n):zero;
    return sub(active,inactive);
});

function moments(a,b,B,strongAtom,weakAtom){
    let H=zero,C=zero;
    let midpointH=zero,midpointC=zero,Hq=zero,Cq=zero;
    const Hd=[zero,zero,zero],Cd=[zero,zero,zero];
    for(let f=0;f<8;f++){
        const hasX=(f&4)!==0,hasY=(f&1)!==0,hasZ=(f&2)!==0;
        const d=count[f],degree=d+2;
        const denom=scale(mul(hasX?a:one,hasZ?b:one),[1,3,12,60][d]);
        const invA=hasX?div(one,a):zero;
        const invB=hasZ?div(one,b):zero;
        const inv=[invA,invB,zero];
        let sum=zero;
        const first=[zero,zero,zero],ownSecond=[zero,zero,zero];
        for(const m of vertices[f]){
            const x=(m>>2)&1,y=hasY?(m&1):strongAtom,z=hasZ?((m>>1)&1):weakAtom;
            const sign=(d-count[m]+Number(hasY)+Number(hasZ))%2?-1:1;
            const vertex=positive(sub(sub(add(B,x?a:zero),y?one:zero),z?b:zero));
            if(vertex[1]===0)continue;
            const f0=scale(power(vertex,degree-2),sign);
            const f1=scale(mul(f0,vertex),degree);
            const f2=scale(f0,degree*(degree-1));
            const derivatives=[x,-z,1];
            sum=add(sum,mul(f0,square(vertex)));
            for(let i=0;i<3;i++)if(derivatives[i]){
                first[i]=add(first[i],scale(f1,derivatives[i]));
                if(x)ownSecond[i]=add(ownSecond[i],scale(f2,derivatives[i]));
            }
        }
        const w=div(weight[d],denom);
        const supportH=positive(div(sum,denom));
        H=add(H,mul(weight[d],supportH));
        midpointH=add(midpointH,mul(midpointWeight[d],supportH));
        Hq=add(Hq,mul(weightDerivative[d],supportH));
        for(let i=0;i<3;i++)Hd[i]=add(Hd[i],mul(w,sub(first[i],mul(inv[i],sum))));
        if(hasX){
            const mixed=sub(first[0],mul(sum,invA)), wHalf=scale(w,.5);
            const supportC=positive(div(mixed,scale(denom,2)));
            C=add(C,mul(weight[d],supportC));
            midpointC=add(midpointC,mul(midpointWeight[d],supportC));
            Cq=add(Cq,mul(weightDerivative[d],supportC));
            for(let i=0;i<3;i++){
                let deriv=sub(ownSecond[i],mul(invA,first[i]));
                if(i===0)deriv=add(deriv,mul(sum,square(invA)));
                Cd[i]=add(Cd[i],mul(wHalf,sub(deriv,mul(inv[i],mixed))));
            }
        }
    }
    return [positive(H),positive(C),Hd,Cd,positive(midpointH),positive(midpointC),Hq,Cq];
}

function denominator(a,b){return add(one,add(square(a),square(b)));}
function efficiency(a,b){return div(square(a),denominator(a,b));}
function efficiencyGradient(a,b){
    const denom=square(denominator(a,b)),a2=square(a),b2=square(b);
    return [div(scale(mul(a,add(one,b2)),2),denom),div(scale(mul(b,a2),-2),denom),zero];
}
function efficiencyHessian(a,b){
    const d=denominator(a,b),d2=square(d),d3=mul(d2,d),a2=square(a),b2=square(b);
    const aa=sub(div(scale(add(one,b2),2),d2),div(scale(mul(a2,add(one,b2)),8),d3));
    const bb=add(div(scale(a2,-2),d2),div(scale(mul(a2,b2),8),d3));
    const ab=div(scale(mul(mul(a,b),sub(a2,add(one,b2))),4),d3);
    return [aa,bb,ab];
}

// The first opposite pair contains the minimum length and this row. Normalize
// by this row's squared length, and bound the minimum using both neighbors.
function oppositeDeficit(a,b){
    const a2=square(a), b2=square(b), twiceB2=scale(b2,2);
    const m=[Math.min(a2[0],twiceB2[0]),Math.min(a2[1],twiceB2[1])];
    const w=add(one,b2), total=add(add(a2,m),scale(w,2));
    const first=div(mul(w,square(positive(sub(a2,twiceB2)))),
        mul(mul(add(m,w),add(a2,w)),total));
    const halfPair=scale(add(a2,m),.5);
    const second=div(scale(mul(a2,square(sub(one,b2))),2),
        mul(mul(add(two,halfPair),add(twiceB2,halfPair)),total));
    return Math.max(0,add(first,second)[0]);
}

function reject(box,strongAtom,weakAtom,comparison){
    const [a,b,B]=box;
    if(comparison.minimumRatio&&b[1]<mul(a,comparison.minimumRatio)[0])return true;
    if(add(a,B)[1]<=0||B[0]>=add(one,b)[1])return true;
    // If only part of the box clips, check an extension of the affine set too.
    const {activationSlope}=comparison;
    const credit=comparison.opposite?mul(tangent,point(oppositeDeficit(a,b)))[0]:0;
    if(comparison.opposite&&credit>=pairSlack[1])return true;
    const constant=add(comparison.constant,point(credit));
    const referenceConstant=add(comparison.referenceConstant,point(credit));
    const T=add(constant,mul(tangent,efficiency(a,b)));
    const support=[0,Math.min(1,positive(add(a,B))[1])];
    const atom=strongAtom&&(support[1]<1)?zero:S;
    if(T[0]>mul(div(q,point(3)),add(atom,mul(q,support)))[1])return true;
    if(strongAtom||weakAtom){
        const shift=mul(S,add(strongAtom?one:zero,weakAtom?b:zero));
        const floor=sub(add(one,b),a);
        const bneg=sub(B,shift);
        if(bneg[0]>=floor[1])return true;
        const halfOwn=add(bneg,scale(a,.5));
        if((!strongAtom||halfOwn[0]>=add(mean,b)[1])
            &&(!weakAtom||halfOwn[0]>=add(mul(mean,b),one)[1]))return true;
    }

    const center=box.map(span=>point((span[0]+span[1])*.5));
    const radius=box.map((span,i)=>point(maxAbs(sub(span,center[i]))));
    const [ca,cb]=center;
    const [H,C,Hd,Cd,midpointH,midpointC,Hq,Cq]=moments(...center,strongAtom,weakAtom);
    const p=efficiency(ca,cb);
    const mid=add(constant,mul(tangent,p));
    const mid0=add(referenceConstant,mul(midpointTangent,p));
    const midq=add(activationSlope,mul(tangentDerivative,p));
    const activationDerivative=sub(add(mul(midq,H),mul(mid,Hq)),scale(mul(C,Cq),2));
    const derivative=efficiencyGradient(ca,cb).map(x=>mul(tangent,x));
    const gradient=derivative.map((x,i)=>sub(add(mul(x,H),mul(mid,Hd[i])),scale(mul(C,Cd[i]),2)));
    const linear=slopes=>slopes.reduce((total,x,i)=>add(total,scale(radius[i],maxAbs(x))),zero);
    const centerMargin=sub(mul(mid0,midpointH),square(midpointC));
    const margin=sub(sub(centerMargin,scale(point(qRadius),maxAbs(activationDerivative))),linear(gradient));
    if(margin[0]<=0)return false;

    const [aa,bb,ab]=efficiencyHessian(a,b);
    const rawRemainder=add(add(scale(square(radius[0]),maxAbs(aa)),scale(square(radius[1]),maxAbs(bb))),
        scale(mul(radius[0],radius[1]),2*maxAbs(ab)));
    const remainderT=scale(mul(tangent,rawRemainder),.5);
    // Integrate the possible hinge crossing over the active own input.
    const totalRadius=add(add(radius[0],radius[1]),radius[2]);
    const remainderC=div(scale(mul(q,square(totalRadius)),2),ca);
    const penalty=add(add(mul(remainderT,H),mul(add(linear(derivative),remainderT),linear(Hd))),
        add(scale(mul(C,remainderC),2),square(add(linear(Cd),remainderC))));
    return margin[0]>penalty[1];
}

const cases=[
    {name:"large ratios",maxA:around(...fixture.largeRatioMaxOwn)[1],constant:add(ordinaryConstant,balanceSlack),
        referenceConstant:add(midpointConstant,balanceSlack),activationSlope:constantDerivative},
    {name:"minimum length",minimumRatio:point(minimumOffRatio),maxA:around(10/7,10/7)[1],constant:add(mean2,pairSlack),
        referenceConstant:add(midpointMean2,pairSlack),activationSlope:mean},
];
if(fixture.pairSlack){
    const slackDomain=fixture.oppositeSlack
        ? {name:"opposite row with efficiency deficit",opposite:true,maxA:3}
        : {name:"adjacent pair slack",maxA:around(10/7,10/7)[1]};
    cases.push({...slackDomain,constant:sub(ordinaryConstant,pairSlack),
        referenceConstant:sub(midpointConstant,pairSlack),activationSlope:constantDerivative});
}
for(const comparison of cases){
    const {name,maxA}=comparison;
    assert(comparison.constant[0]>0);
    for(const [pY,pZ] of [[0,0],[0,1],[1,0],[1,1]]){
        const pending=[[[around(1/500,1/500)[0],maxA],[0,1],[0,2]]];
        let checked=0;
        while(pending.length){
            const box=pending.pop();
            checked++;
            if(reject(box,pY,pZ,comparison))continue;
            const widths=box.map(([l,h])=>h-l);
            const axis=widths.indexOf(Math.max(...widths));
            assert(widths[axis]>2**-20&&checked<12000000,JSON.stringify({name,pY,pZ,box}));
            const [lo,hi]=box[axis],mid=(lo+hi)*.5;
            const lower=box.slice(),upper=box.slice();
            lower[axis]=[lo,mid];upper[axis]=[mid,hi];
            pending.push(upper,lower);
        }
        console.log(`${name}, atoms ${pY},${pZ}: ${checked} boxes`);
    }
}
