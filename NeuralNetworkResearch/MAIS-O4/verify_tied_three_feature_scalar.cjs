"use strict";

// Uniform near-equilateral comparison, independent of the exterior proof.
// See TIED-SCALAR-NEAR.md for the reduction to a scalar radial profile.
const assert = require("node:assert/strict");
const {point,add,sub,mul,div,square,sqrt} = require("./verify_four_line_global_localization.cjs");
const {rat,pow,profileRoot,profileEnclosure,variable,jc,scaled,plus,minus,product,
    reciprocal,quotient,power,profiledCurvature} = require("./verify_tied_three_feature_projection.cjs");
const zero=point(0), one=point(1), two=point(2), half=rat(1,2), third=rat(1,3);
const range=(a,b)=>[a[0],b[1]];
const activation=range(rat(967,1000),one);
const ceiling=rat(35,100), deficit=rat(3,1000), imbalance=rat(162,1000);
const wMin=sub(one,mul(two,ceiling)), sMin=sub(one,ceiling), sMax=sub(one,wMin);
const pMin=sub(sMin,deficit), k=rat(7,100), penalty=rat(175,1000000);
const cutoff=rat(425,1000);

function shape(q,p,d){
    const mu=mul(q,half), S=sub(one,q), variance=mul(q,sub(third,mul(q,rat(1,4))));
    const radius2=sub(div(one,p),one), y=sqrt(sub(mul(two,radius2),square(d)));
    const u=mul(half,add(y,d)), v=mul(half,sub(y,d));
    const uv=mul(half,sub(radius2,square(d))), beta0=mul(mu,radius2);
    return {q,S,mu,p,u,v,variance,beta0,y,uv};
}

// At beta <= -cutoff, even the lost own-input second moment exceeds
// the affine row loss. This argument permits every sign pattern.
function checkDeepOffsets(){
    const qMin=point(activation[0]), muMin=mul(half,qMin);
    const maxSum=sqrt(mul(two,sub(div(one,pMin),one)));
    const support=mul(sub(one,muMin),maxSum);
    assert(add(cutoff,support)[1]<1);
    const lower=point(sub(cutoff,support)[0]), c=rat(65,100);
    // x_+^3 dominates this quadratic on [lower,1].
    const bound=x=>add(add(pow(cutoff,3),mul(mul(point(3),square(cutoff)),sub(x,cutoff))),
        mul(c,square(sub(x,cutoff))));
    assert(lower[1]<0 && bound(lower)[1]<0 && bound(zero)[1]<0);
    assert(mul(two,cutoff)[0]>c[1]);
    const maxVariance=mul(qMin,sub(third,mul(half,muMin)));
    const minNoiseVariance=mul(rat(1,12),sub(div(one,sMax),one));
    const missed=mul(mul(qMin,third),add(pow(cutoff,3),mul(c,minNoiseVariance)));
    assert(missed[0]>mul(maxVariance,sub(one,pMin))[1]);
}

// For beta=-t in [-cutoff,0], the preceding support test permits the
// all-negative orientation. Replace both reflected partners by uniforms
// and extend the integral to the positive quadrant to bound the tails.
function negativeOffset([q,p,d,t]){
    const {mu,S,variance,y,uv,beta0}=shape(q,p,d);
    const ell=add(mul(sub(one,mu),y),t), gammaMagnitude=add(t,beta0);
    const upper=n=>div(pow(ell,n+2),mul(point((n+1)*(n+2)),uv));
    const N=mul(mul(q,rat(1,6)),upper(3)), M=add(mul(two,N),mul(S,upper(2)));
    const F0=add(square(mu),mul(p,variance)), C0=add(variance,mul(mu,sub(mu,t)));
    assert(C0[0]>0);
    const clipping=add(mul(F0,M),mul(N,add(mul(two,C0),N)));
    return clipping[1]<mul(mul(variance,p),square(gammaMagnitude))[0];
}

// The root test also excludes larger gains at offsets outside the bracket.
// Compute both slopes while holding the centered intercept fixed.
function shell([q,p,d]){
    const data=shape(q,p,d), {S,mu,variance,beta0,y,uv,v}=data;
    assert(v[0]>0 && beta0[0]>.04);
    const root=profileRoot(data);
    if(!root)return false;
    const beta=add(beta0,root), h=sub(one,mu), ell=sub(mul(h,y),beta);
    if(ell[0]<=0||ell[1]>=v[0])return false;
    const moment=n=>div(mul(square(q),pow(ell,n+2)),mul(point((n+1)*(n+2)),uv));
    const J2=moment(2), J3=moment(3), m=add(mu,beta);
    const N=mul(mul(q,rat(1,6)),J3), M=add(mul(two,N),mul(S,J2));
    const C=add(add(variance,mul(mu,m)),N), H=sub(add(div(variance,p),square(m)),M);
    const a=div(C,H);
    const tailSlope=coefficient=>{
        const derivative=(n,J)=>mul(J,sub(div(coefficient,uv),div(mul(point(n+2),h),mul(ell,y))));
        return add(mul(mul(mul(a,add(one,a)),mul(q,third)),derivative(3,J3)),
            mul(mul(square(a),S),derivative(2,J2)));
    };
    const dp=div(add(mul(variance,square(a)),tailSlope(half)),square(p));
    return dp[0]>k[1] && tailSlope(one)[1]<mul(point(-2),penalty)[0];
}

// Jet axes 0 and 2 are y=sqrt(2/p-2) and gamma=beta-mu*(1/p-1).
// Axis 1 is unused. Work with the premium to remove the affine cancellation.
function radialBound([q,p],cap){
    const data=shape(q,p,zero), {mu,variance,S}=data;
    let root=[-.04,0]; // certified by the shell
    for(let i=0;i<6;i++){
        const image=profileEnclosure(data,root).image;
        root=[Math.max(root[0],image[0]),Math.min(root[1],image[1])];
        assert(root[0]<=root[1]);
    }
    const y=variable(data.y,0), gamma=variable(root,2);
    const y2=power(y,2), s=reciprocal(plus(jc(1),scaled(y2,half)));
    const ell=minus(minus(scaled(y,sub(one,mu)),scaled(y2,mul(mu,half))),gamma);
    const moment=n=>scaled(quotient(power(ell,n+2),y2),mul(square(q),rat(4,(n+1)*(n+2))));
    const N=scaled(moment(3),mul(q,rat(1,6))), M=plus(scaled(N,two),scaled(moment(2),S));
    const F0=plus(jc(square(mu)),scaled(s,variance)), t=product(s,gamma);
    const s2M=product(power(s,2),M), sN=product(s,N), sC0=plus(F0,scaled(t,mu));
    const denominator=minus(plus(scaled(s,variance),power(plus(jc(mu),t),2)),s2M);
    const clipping=plus(product(F0,s2M),plus(scaled(product(sC0,sN),two),power(sN,2)));
    const numerator=minus(clipping,scaled(product(s,power(t,2)),variance));
    const premium=quotient(numerator,denominator);
    if(premium.dd[5][1]>=0)return false;
    const yy=profiledCurvature({premium})[0];
    const change=sub(mul(two,mul(p,data.y)),div(one,data.y));
    const second=div(add(yy,mul(change,premium.d[0])),mul(pow(p,4),square(data.y)));
    return mul(half,second)[1]<cap[0];
}

function cover(label,domain,weights,accept,limit){
    const pending=[domain];
    let checked=0;
    while(pending.length&&checked<limit){
        const box=pending.pop();
        checked++;
        if(accept(box))continue;
        const widths=box.map(([l,h],i)=>(h-l)*weights[i]);
        const i=widths.indexOf(Math.max(...widths)), [l,h]=box[i], mid=(l+h)/2;
        assert(l<mid && mid<h);
        const left=box.slice(), right=box.slice();
        left[i]=[l,mid]; right[i]=[mid,h]; pending.push(left,right);
    }
    console.log(label,JSON.stringify({checked,open:pending.length,next:pending.at(-1)}));
    assert.equal(pending.length,0,label+" incomplete");
}

function main(){
    const upper=div(ceiling,mul(point(4),mul(wMin,square(sMin))));
    const ideal2=mul(upper,square(sub(ceiling,wMin)));
    const error2=div(mul(two,deficit),mul(sMin,pMin));
    assert(mul(half,error2)[1]<square(div(wMin,sMax))[0]); // orientation
    const remainder=sub(square(imbalance),add(ideal2,error2));
    assert(remainder[0]>0&&square(remainder)[0]>mul(point(4),mul(ideal2,error2))[1]);
    const domain=[activation,range(pMin,sMax),range(zero,imbalance)];
    checkDeepOffsets();
    cover("negative intercept",[...domain,range(zero,cutoff)],[1,1,.15,1],negativeOffset,10000);
    cover("signed shell",domain,[1,1,.2],shell,50000);
    const caps=[135,220,300,380].map(c=>rat(c,1000000));
    const center=rat(2,3);
    const axis=[sMax,...[1,2,3].map(i=>add(center,mul(rat(i,4),sub(sMin,center)))),sMin];
    let tangent=zero;
    for(let i=0;i<4;i++){
        if(i>0)assert(caps[i-1][1]<caps[i][0]);
        cover("radial "+i,[activation,range(axis[i+1],axis[i])],[1,1],
            box=>radialBound(box,caps[i]),50000);
        tangent=add(tangent,mul(rat(7-2*i,16),caps[i]));
    }
    const retained=div(penalty,add(one,div(mul(two,penalty),mul(k,mul(sMin,pMin)))));
    const lower=div(wMin,mul(point(4),mul(ceiling,square(sMax))));
    const loss=mul(point(3),mul(retained,lower));
    assert(tangent[1]<loss[0]);
    console.log("scalar near certified",JSON.stringify({tangent,loss}));
}
main();
