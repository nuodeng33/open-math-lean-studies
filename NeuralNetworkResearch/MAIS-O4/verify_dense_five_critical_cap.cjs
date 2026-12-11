"use strict";

// Outward interval cover of the two-coordinate necessary conditions in DENSE-FIVE-CRITICAL-CAP.md.
const assert = require("node:assert/strict");
const {point, add, sub, mul, div, square, sqrt} = require("./verify_four_line_global_localization.cjs");
const {centeredMoment, safeSqrt} = require("./verify_dense_pentagon_cap.cjs");
const {gainUpper: rowBound, certifyRowCaps, certifyResponseBounds} = require("./verify_dense_five_critical_cap_rows.cjs");

const q=(n,d)=>div(point(n),point(d));
const sc=(x,n,d=1)=>mul(x,d===1?point(n):q(n,d));
const one=point(1), two=point(2), half=point(.5), G=q(272,1000000);
const quantitative = process.argv.includes("--quantitative");
const eta = quantitative ? q(1, 10000000000) : point(0);
const responseFloor = quantitative ? sub(one, eta) : one;
const curvatureSlack = quantitative ? q(600, 10000000000) : point(0);
const {caps, cells: rowCapCells, stripCells} = certifyRowCaps(responseFloor[0]);
const prerequisites = certifyResponseBounds(caps, responseFloor[0]);
console.log(JSON.stringify({
    rowBins: caps.length,
    rowCapCells,
    ...(quantitative ? {eta, responseFloor, curvatureSlack, stripCells} : {}),
    ...prerequisites,
}));
const bins = caps.length;
// certifyResponseBounds gives tr(F) < 2.107 under padding stability.
const tmax=quantitative?q(1107000001,1000000000):q(1107,1000);
const trace=q(2107,1000), detmax=square(q(2107,2000));
const curvatureTarget=T=>quantitative?sub(sc(T,1,12),point(curvatureSlack[1])):sc(T,1,12);
// The prerequisite also verifies a < 0.96 and the resulting lower bound on beta.
const maxA=q(96,100), minA=q(21,100), minBeta=q(1,100), eBound=q(27,10000);
const pos=x=>[Math.max(0,x[0]),Math.max(0,x[1])];
const int=(x,y)=>[Math.max(x[0],y[0]),Math.min(x[1],y[1])];
const power=(x,n)=>{let y=one;for(let i=0;i<n;i++)y=mul(y,x);return y;};
const pentagonCap=sc(add(one,sqrt(point(5))),1,4);
const cos=quantitative?add(pentagonCap,q(1,100000000000)):pentagonCap;
const sin=sqrt(sub(one,square(cos)));
const farCos=sub(sc(square(cos),2),one), b=div(sin,cos), B=div(sc(mul(sin,cos),2),farCos);
const tanSum=add(b,B), tanSq=add(square(b),square(B));
const nearFloor=mul(tmax,square(cos)),farFloor=mul(tmax,square(farCos));
const largestSupport=sc(sqrt(point(3)),1,2);
const variance=p=>pos(sub(div(one,p),one));

const tables=new Map(),budgetCache=new Map();
function others(capacity,common,largest,middle=common){
    const key=capacity+":"+common+":"+middle+":"+largest;
    const tableKey=common+":"+middle;
    if(budgetCache.has(key))return budgetCache.get(key);
    if(!tables.has(tableKey)){
        let maximum=-Infinity;
        const single=Array.from({length:2*bins+1},(_,i)=>{
            if(i>=common&&i<bins)maximum=Math.max(maximum,caps[i]);
            return maximum;
        });
        const table=single.map((_,cap)=>{
            let best=-Infinity;
            for(let i=middle;i<bins&&i<=cap;i++)best=Math.max(best,caps[i]+single[cap-i]);
            return best;
        });
        tables.set(tableKey,table);
    }
    const twoRows=tables.get(tableKey);
    let best=-Infinity;
    for(let i=Math.max(common,largest);i<bins&&i<=capacity;i++)best=Math.max(best,caps[i]+twoRows[capacity-i]);
    budgetCache.set(key,best);
    return best;
}
const floorIndex=x=>Math.max(0,Math.ceil(sc(x,bins)[0])-1);
// Partner efficiency floors change only at these points of the x3 coordinate.
const breaks=[];
for(const floor of [nearFloor,farFloor]){
    for(let i=1;i<=bins;i++)breaks.push(sc(floor,i,bins)[1]);
}
breaks.sort((a,b)=>a-b);

function supportUpper(p,T,m,shape){
    const s=safeSqrt(variance(p)), f=point(shape[1]), k=point(div(point(m),point(T[1]))[0]);
    const vertex=div(f,sc(k,2));
    const evalAt=z=>add(sub(half,k),sub(mul(f,point(z)),mul(k,square(point(z)))))[1];
    if(vertex[1]<s[0])return evalAt(s[0]);
    if(vertex[0]>s[1])return evalAt(s[1]);
    return add(sub(half,k),div(square(f),sc(k,4)))[1];
}
function momentUpper(k,a,coeffs,m,support){
    const center=Math.min(-minBeta[0],sub(half,div(point(m),a))[1]);
    const first=centeredMoment(point(center),coeffs,k)[1];
    const raw=support(m);
    if(raw<=0)return 0;
    const lower=coeffs.map(z=>point(z[0]));
    const rawCenter=sub(point(raw),sc(lower.reduce(add,point(0)),1,2));
    return Math.min(first,centeredMoment(point(rawCenter[1]),lower,k)[1]);
}
function lowerMean(a,coeffs,support){
    const mass=add(one,a);
    let lower=sub(half,mul(eBound,mass))[0];
    for(let k=0;k<3;k++){
        const j2=point(momentUpper(2,a,coeffs,lower,support));
        lower=Math.max(lower,sub(half,sc(mul(mass,j2),1,2))[0]);
    }
    return lower;
}
function curvatureUpper(p,T,a,R,x,bias){
    const counts=R[0]>0?div(point(x),R):[0,1];
    const r=[Math.min(counts[0],q(1,3)[0]),Math.min(counts[1],q(1,3)[1])];
    const lambda=variance(p);
    const c=safeSqrt(pos(mul(lambda,r)));
    const u=safeSqrt(pos(sc(mul(lambda,sub(one,r)),1,2)));
    const shape=r[1]>=q(1,3)[0]?largestSupport:
        add(safeSqrt(sc(sub(one,point(r[1])),1,2)),sc(safeSqrt(point(r[1])),1,2));
    const beta=Math.max(minBeta[0],sub(div(point(bias),a),half)[0]);
    const dHi=Math.min(supportUpper(p,T,bias,shape),add(u,sub(sc(c,1,2),point(beta)))[1]);
    if(dHi<=0)return -curvatureTarget(T)[0];
    const hi=point(dHi), xhi=Math.min(1,pos(sub(one,div(point(c[0]),hi)))[1]);
    const qhi=pos(sub(sc(c,1,2),point(beta)))[1];
    const yhi=qhi===0?0:Math.min(q(1,3)[1],div(point(qhi),add(point(u[0]),point(qhi)))[1]);
    const xx=point(xhi),yy=point(yhi);
    const base=add(add(one,xx),add(square(xx),power(xx,3)));
    const base5=add(one,div(power(xx,4),base));
    const base6=add(one,div(add(power(xx,4),power(xx,5)),base));
    // The raw-denominator loss 2*y^4 is at most y^3*(1-x^4).
    const inflation=div(one,sub(one,power(yy,3)));
    const rat5=mul(base5,inflation),rat6=mul(base6,inflation);
    if(yhi>0&&xhi<1){
        const denom=sub(sub(one,power(xx,4)),sc(power(yy,4),2));
        if(denom[0]>0){
            rat5[1]=Math.min(rat5[1],div(sub(sub(one,power(xx,5)),sc(power(yy,5),2)),denom)[1]);
            rat6[1]=Math.min(rat6[1],div(sub(sub(one,power(xx,6)),sc(power(yy,6),2)),denom)[1]);
        }
    }
    const aa=point(a[1]);
    const weight=div(mul(aa,add(sc(aa,2),one)),sc(add(aa,one),3));
    const numerator=add(sc(mul(hi,rat5),1,5),sc(mul(weight,mul(square(hi),rat6)),1,5));
    return sub(numerator,curvatureTarget(T))[1];
}
function angularExcludes(geom,Rhi,x2,x3){
    const x1=sub(point(Rhi),add(point(x2),point(x3)));
    if(x1[1]<=0)return true;
    const Z=add(mul(square(b),point(x2)),mul(square(B),point(x3)));
    const C=add(mul(b,point(x2)),mul(B,point(x3)));
    return add(Z,div(square(pos(sub(C,geom.V))),point(x1[1])))[0]>geom.U[1];
}
function coefficientLimit(geom,Rhi,lower,upper,third=null){
    for(let k=0;k<10;k++){
        const middle=(lower+upper)/2;
        if(angularExcludes(geom,Rhi,middle,third??middle))upper=middle;
        else lower=middle;
    }
    return upper;
}
function star(r,x2Hi,x3Hi){
    const third=sc(point(r),1,3).map(z=>Math.max(0,Math.min(z,x3Hi,x2Hi)));
    const rest=sub(point(r),third);
    const second=sc(rest,1,2).map(z=>Math.max(0,Math.min(z,x2Hi)));
    return [pos(sub(rest,second)),second,third];
}
function starSupport(R,x2Hi,x3Hi){
    if(R[0]<=0)return largestSupport;
    const fractions=star(R[0],x2Hi,x3Hi).map(z=>pos(div(z,point(R[0]))));
    return int(sc(fractions.map(safeSqrt).reduce(add,point(0)),1,2),[0,largestSupport[1]]);
}
function gainUpper(p,T,a,R,x2Hi,x3Hi){
    const left=star(R[0],x2Hi,x3Hi),right=star(R[1],x2Hi,x3Hi);
    const coeffs=left.map((x,i)=>safeSqrt(pos(div([x[0],right[i][1]],a))));
    const shape=starSupport(R,x2Hi,x3Hi);
    const support=bias=>supportUpper(p,T,bias,shape);
    const bias=lowerMean(a,coeffs,support);
    const saving=sc(mul(mul(a,add(one,a)),point(momentUpper(3,a,coeffs,bias,support))),1,3);
    return sub(saving,sc(mul(p,square(sub(T,one))),1,12))[1];
}
function constrainedRatios(p,T,a,R,x2Hi,x3Lo,x3Hi,bias,meanUpper=half){
    const x3Up=Math.min(x2Hi,x3Hi,sc(R,1,3)[1]);
    if(x3Up<x3Lo)return {score:-Infinity};
    const shape=starSupport(R,x2Hi,x3Up);
    const threshold=supportUpper(p,T,bias,shape);
    if(threshold<=0)return {score:-Infinity};
    const remaining=sub(point(R[0]),point(x3Up));
    const minX2=Math.max(x3Lo,Math.min(x2Hi,sc(remaining,1,2)[0]));
    const minX1=Math.max(sc(point(R[0]),1,3)[0],sc(remaining,1,2)[0],sub(remaining,point(x2Hi))[0]);
    // At fixed raw threshold, consecutive moment ratios decrease with each coefficient.
    const coefficients=[minX1,minX2,x3Lo].map(x=>point(safeSqrt(pos(div(point(x),a)))[0]));
    const center=sub(point(threshold),sc(coefficients.reduce(add,point(0)),1,2));
    const j1=centeredMoment(point(center[1]),coefficients,1);
    const aa=point(a[1]), weight=div(mul(aa,add(sc(aa,2),one)),sc(add(aa,one),3));
    if(j1[0]<=0){
        const r31=square(point(threshold));
        const score=sub(add(mul(meanUpper,point(threshold)),mul(weight,r31)),curvatureTarget(T))[1];
        return {score, r32:threshold, r31:r31[1]};
    }
    const j2=centeredMoment(point(center[1]),coefficients,2);
    const j3=centeredMoment(point(center[1]),coefficients,3);
    const score=sub(div(add(mul(meanUpper,j2),mul(weight,j3)),j1),curvatureTarget(T))[1];
    return {score, r31:div(j3,j1)[1], r32:j2[0]>0?div(j3,j2)[1]:threshold};
}
function deficitLower(p,T,a,R,x2Hi,x3Lo,x3Hi,x2Lo){
    const upperX1=sub(sub(point(R[1]),point(x3Lo)),point(x2Lo))[1];
    const lowerX1=Math.max(sc(point(R[0]),1,3)[0],sub(sub(R,point(x2Hi)),point(x3Hi))[0]);
    if(upperX1<=0||lowerX1<=0)return 0;
    const C=add(mul(b,point(x2Lo)),mul(B,point(x3Lo)));
    const Z=add(mul(square(b),point(x2Lo)),mul(square(B),point(x3Lo)));
    const g0=sub(add(Z,div(square(C),point(upperX1))),T);
    const gam=Math.min(sc(tanSum,2)[1],div(sc(add(mul(b,point(x2Hi)),mul(B,point(x3Hi))),2),point(lowerX1))[1]);
    const A=mul(sin,safeSqrt(R)), B0=safeSqrt(pos(sub(trace,a)));
    const denom=mul(detmax,add(div(square(add(mul(A,point(gam)),B0)),p),tmax));
    let result=div(square(mul(A,pos(g0))),denom)[0];
    if(gam>0){
        const lowerV=div(pos(sub(g0,sub(trace,sc(T,2)))),point(gam));
        result=Math.max(result,div(mul(p,square(lowerV)),detmax)[0]);
    }
    return Math.max(0,result);
}
function gainPiece(p,T,a,R,lower,upper,baseCapacity,x2Hi,x2Lo,eLo=0){
    const minX1=Math.max(sc(R,1,3)[0],sub(sub(R,point(x2Hi)),point(upper))[0]);
    const deficit=deficitLower(p,T,a,R,x2Hi,lower,upper,x2Lo);
    const capacity=Math.max(0,Math.min(baseCapacity,Math.floor(sc(sub(sub(two,p),point(deficit)),bins)[1])));
    const common=floorIndex(div(point(lower),nearFloor));
    const middle=floorIndex(div(point(x2Lo),nearFloor));
    const largest=Math.max(floorIndex(div(point(Math.max(0,minX1)),nearFloor)),floorIndex(div(point(lower),farFloor)));
    const cap=others(capacity,common,Math.max(largest,middle),middle);
    if(cap===-Infinity)return {margin:Infinity,lower,upper};
    const actual=sub(point(gainUpper(p,T,a,R,x2Hi,upper)),square(point(eLo)))[1];
    const required=sub(add(G,sc(point(deficit),1,12)),q(cap,1000000000))[0];
    return {margin:required-actual,required,actual,lower,upper,x2Hi,x2Lo,deficit,common,middle,largest,eLo};
}

const counts={}, marginMin={};
let pieces=0,hardest,deepest;
function pass(type,margin){
    counts[type]=(counts[type]??0)+1;
    if(Number.isFinite(margin))marginMin[type]=Math.min(marginMin[type]??Infinity,margin);
    return true;
}
function test(box,capacity,depth){
    const [p,T]=box,a=int(mul(p,T),[minA[0],maxA[1]]);
    if(a[0]>a[1])return pass("length");
    const need=sub(G,q(others(capacity,0,0),1000000000))[0],crude=rowBound(p,T);
    if(crude<need)return pass("row budget",need-crude);
    const R=pos(mul(T,sub(one,p))), geom={V:safeSqrt(pos(mul(sub(T,responseFloor),sub(tmax,T)))),U:sub(trace,T)};
    if(R[1]<=0)return pass("geometry");
    const upper=coefficientLimit(geom,R[1],0,sc(R,1,3)[1]);
    const equal=safeSqrt(sc(variance(p),1,3));
    const bias=lowerMean(a,[equal,equal,equal],bias=>supportUpper(p,T,bias,largestSupport));
    const ratioCeiling=curvatureUpper(p,T,a,R,upper,bias);
    if(ratioCeiling<0)return pass("curvature",-ratioCeiling);
    let lower=0,hi=upper;
    for(let k=0;k<10;k++){
        const middle=(lower+hi)/2;
        if(curvatureUpper(p,T,a,R,middle,bias)<0)lower=middle;
        else hi=middle;
    }
    if(angularExcludes(geom,R[1],lower,lower))return pass("geometry");
    let worst;
    function checkPiece(loBin,hiBin,lo,hi){
        pieces++;
        let x2Hi=coefficientLimit(geom,R[1],lo,sc(sub(point(R[1]),point(lo)),1,2)[1],lo);
        let result=gainPiece(p,T,a,R,lo,hi,capacity,x2Hi,lo);
        if(result.margin>0){
            if(Number.isFinite(result.margin))worst=Math.min(worst??Infinity,result.margin);
            return true;
        }
        const localRatio=constrainedRatios(p,T,a,R,x2Hi,lo,hi,bias);
        if(localRatio.score<0){
            counts["piece curvature"]=(counts["piece curvature"]??0)+1;
            return true;
        }
        // A necessary saving buys both a bias-penalty floor and a tighter padding PSD guard.
        const affinePenalty=sc(mul(p,square(sub(T,one))),1,12);
        const clipCost=pos(add(point(result.required),affinePenalty));
        function fromRatio(ratio) {
            const denominator=sc(mul(point(a[1]),point(ratio)),2);
            return denominator[0]>0?Math.max(0,div(sc(clipCost,3),denominator)[0]):0;
        }
        const eLo=fromRatio(localRatio.r32), padLo=fromRatio(localRatio.r31);
        const responseSlack=sub(sub(T,responseFloor),point(padLo));
        if(responseSlack[1]<0){
            counts["padding slope"]=(counts["padding slope"]??0)+1;
            return true;
        }
        const newV=safeSqrt(pos(mul(pos(responseSlack),sub(tmax,T))))[1];
        const padGeom={V:[0,Math.min(geom.V[1],newV)],U:geom.U};
        if(angularExcludes(padGeom,R[1],lo,lo)){
            counts["padding geometry"]=(counts["padding geometry"]??0)+1;
            return true;
        }
        x2Hi=coefficientLimit(padGeom,R[1],lo,x2Hi,lo);
        const meanUpper=point(sub(half,point(eLo))[1]);
        if(constrainedRatios(p,T,a,R,x2Hi,lo,hi,bias,meanUpper).score<0){
            counts["padding curvature"]=(counts["padding curvature"]??0)+1;
            return true;
        }
        let x2Lo=lo, x2Trial=x2Hi;
        for(let k=0;k<6;k++){
            const trial=(x2Lo+x2Trial)/2;
            if(constrainedRatios(p,T,a,R,trial,lo,hi,bias,meanUpper).score<0)x2Lo=trial;
            else x2Trial=trial;
        }
        result=gainPiece(p,T,a,R,lo,hi,capacity,x2Hi,x2Lo,eLo);
        if(result.margin>0){
            if(Number.isFinite(result.margin))worst=Math.min(worst??Infinity,result.margin);
            return true;
        }
        if(loBin>hiBin){
            const item={box,depth,ratioCeiling,...result};
            if(!hardest||result.margin<hardest.margin)hardest=item;
            if(!deepest||depth>deepest.depth||(depth===deepest.depth&&result.margin<deepest.margin))deepest=item;
            return false;
        }
        const mid=Math.floor((loBin+hiBin)/2),split=breaks[mid];
        return checkPiece(loBin,mid-1,lo,split)&&checkPiece(mid+1,hiBin,split,hi);
    }
    const first=breaks.findIndex(x=>x>lower);
    let last=breaks.findIndex(x=>x>=upper);
    if(last<0)last=breaks.length;
    return checkPiece(first<0?breaks.length:first,last-1,lower,upper)?pass("gain",worst):false;
}

const lo=35,hi=bins,limit=12000,queue=[];
for(let i=lo;i<hi;i++){
    const p=[q(i,bins)[0],Math.min(1,q(i+1,bins)[1])],capacity=2*bins-i;
    const need=sub(G,q(others(capacity,0,0),1000000000))[0];
    let top=0;
    for(let j=442;j>=400;j--){
        const lower=j===400?Math.min(q(j,400)[0],responseFloor[0]):q(j,400)[0];
        const T=[lower,Math.min(tmax[1],q(j+1,400)[1])];
        if(rowBound(p,T)>=need){top=T[1];break;}
    }
    if(top<=1){pass("initial budget");continue;}
    queue.push({box:[p,[responseFloor[0],top]],capacity,depth:0});
}
let checked=0,maxDepth=0;
while(checked<limit&&checked<queue.length){
    const {box,capacity,depth}=queue[checked++];
    maxDepth=Math.max(maxDepth,depth);
    if(test(box,capacity,depth))continue;
    const widths=box.map((r,i)=>(r[1]-r[0])*(i===0?2:1));
    const axis=widths[0]>=widths[1]?0:1;
    assert(widths[axis]>2**-24,JSON.stringify({box,hardest}));
    const mid=(box[axis][0]+box[axis][1])/2,left=box.slice(),right=box.slice();
    left[axis]=[box[axis][0],mid];right[axis]=[mid,box[axis][1]];
    queue.push({box:left,capacity,depth:depth+1},{box:right,capacity,depth:depth+1});
}
const open=queue.length-checked;
assert.equal(open,0,JSON.stringify({checked,pieces,open,maxDepth,hardest,deepest,next:queue[checked]}));
console.log(JSON.stringify({checked,pieces,open,maxDepth,counts,marginMin}));
