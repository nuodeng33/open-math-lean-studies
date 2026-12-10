"use strict";

const assert = require("node:assert/strict");
const {point,add,sub,mul,div,square} = require("./verify_four_line_global_localization.cjs");

const rational = (a,b) => div(point(a),point(b));
const one=point(1), half=rational(1,2), third=rational(1,3);
const quarter=rational(1,4), variance=rational(1,12);
const gapAllowance=rational(2826,10**8), biasBound=rational(1,400);

function certifyBiasRatio(){
    // x is the equal off magnitude and t=(x-beta)/x on the clipped interval.
    const pending=[[[1/4,rational(127,100)[1]],[0,1]]];
    let count=0;
    while(pending.length){
        const box=pending.pop(),[x,t]=box;
        count++;
        const x2=square(x), t4=square(square(t));
        if(div(mul(x2,t4),point(24))[1]<biasBound[0])continue;

        const p=div(one,add(one,mul(point(2),x2)));
        const beta=mul(x,sub(one,t));
        const affineCross=add(third,mul(half,beta));
        const affineSquare=add(square(add(half,beta)),div(variance,p));
        const affineGain=add(quarter,mul(variance,p));
        const tail=div(mul(mul(x2,x),mul(t4,t)),point(60));
        const deficit=mul(mul(variance,p),square(sub(beta,x2)));
        const correction=mul(tail,add(add(affineGain,affineCross),mul(quarter,tail)));
        const permitted=mul(gapAllowance,sub(affineSquare,tail));
        if(sub(sub(deficit,correction),permitted)[0]>0)continue;

        const widths=box.map(([lo,hi])=>hi-lo);
        const axis=widths[0]>=widths[1]?0:1;
        assert(widths[axis]>2**-18&&count<200000,JSON.stringify(box));
        const [lo,hi]=box[axis], mid=(lo+hi)/2;
        const lower=box.slice(), upper=box.slice();
        lower[axis]=[lo,mid];
        upper[axis]=[mid,hi];
        pending.push(lower,upper);
    }
    return count;
}

const projectionColumnBound=rational(137,100);
assert(square(sub(mul(point(2),projectionColumnBound),one))[0]>3);
const diagonalFactor=mul(point(6),mul(square(projectionColumnBound),biasBound));
const maxLength=div(add(rational(882,1000),diagonalFactor),sub(one,diagonalFactor));
assert(maxLength[1]<rational(937,1000)[0]);
const maxBias=mul(biasBound,add(maxLength,one));
const perturbationNorm=mul(point(18),maxBias);
assert(perturbationNorm[1]<rational(872,10000)[0]);
assert(mul(diagonalFactor,add(maxLength,one))[1]<rational(55,1000)[0]);
assert(div(perturbationNorm,add(point(2),perturbationNorm))[1]<rational(42,1000)[0]);
assert(square(rational(1415,1000))[0]>2);
assert(mul(half,mul(rational(1415,1000),perturbationNorm))[1]<rational(62,1000)[0]);

console.log("dense tied bias ratio below 1/400 and spectral bounds certified on",certifyBiasRatio(),"boxes");
