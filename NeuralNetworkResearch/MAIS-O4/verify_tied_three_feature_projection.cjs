"use strict";

// Profile curvature on projector null directions and derivative bounds on nearby rows.
const assert=require('node:assert/strict');
const {readFileSync}=require('node:fs');
const {point,around,add,sub,mul,div,square,sqrt}=require('./verify_four_line_global_localization.cjs');
const N=3, zero=point(0), one=point(1), two=point(2);
const rat=(p,q)=>div(point(p),point(q));
const pairs=Array.from({length:N},(_,i)=>Array.from({length:N-i},(_,k)=>[i,i+k])).flat();
const zeroVector=Array(N).fill(zero), zeroMatrix=Array(pairs.length).fill(zero);
const constant=value=>({value,d:zeroVector,dd:zeroMatrix});
const variable=(value,i)=>({value,d:zeroVector.map((z,j)=>i===j?one:z),dd:zeroMatrix});
const scaled=(x,c)=>({value:mul(x.value,c),d:x.d.map(y=>mul(y,c)),dd:x.dd.map(y=>mul(y,c))});
const plus=(x,y)=>({value:add(x.value,y.value),d:x.d.map((z,i)=>add(z,y.d[i])),dd:x.dd.map((z,i)=>add(z,y.dd[i]))});
const minus=(x,y)=>({value:sub(x.value,y.value),d:x.d.map((z,i)=>sub(z,y.d[i])),dd:x.dd.map((z,i)=>sub(z,y.dd[i]))});
function product(x,y){
    const d=x.d.map((z,i)=>add(mul(z,y.value),mul(x.value,y.d[i])));
    const dd=pairs.map(([i,j],k)=>add(add(mul(x.dd[k],y.value),mul(x.value,y.dd[k])),
        add(mul(x.d[i],y.d[j]),mul(x.d[j],y.d[i]))));
    return {value:mul(x.value,y.value),d,dd};
}
function composition(x,value,u,v){
    return {value,d:x.d.map(z=>mul(u,z)),dd:pairs.map(([i,j],k)=>add(mul(u,x.dd[k]),mul(v,mul(x.d[i],x.d[j]))))};
}
function reciprocal(x){
    const y=div(one,x.value), u=mul(point(-1),square(y)),v=mul(two,mul(square(y),y));
    return composition(x,y,u,v);
}
const quotient=(x,y)=>product(x,reciprocal(y));
function power(x,n){
    let u=one;
    for(let i=0;i<n-2;i++)u=mul(u,x.value);
    return composition(x,mul(u,square(x.value)),mul(point(n),mul(u,x.value)),mul(point(n*(n-1)),u));
}
const sum=values=>values.reduce(plus,constant(zero));

const jc=x=>constant(typeof x==='number'?point(x):x);
const normedSqrt=x=>{
    const v=sqrt(x.value), inv=div(one,v);
    return composition(x,v,mul(inv,rat(1,2)),mul(mul(square(inv),inv),rat(-1,4)));
};
function positivePower(x,n){
    const clipped=x.value.map(v=>Math.max(0,v));
    let second=one;
    for(let i=0;i<n-2;i++)second=mul(second,clipped);
    return composition(x,mul(second,square(clipped)),mul(point(n),mul(second,clipped)),mul(point(n*(n-1)),second));
}
function rowPremium(activation,first,third,shift,index){
    const q=activation,S=sub(one,q), mu=mul(q,rat(1,2)), variance=mul(q,sub(rat(1,3),mul(q,rat(1,4))));
    const w1=variable(first,0),w3=variable(third,1),d=variable(shift,2);
    const w=[w1,minus(minus(jc(1),w1),w3),w3], [j,k]=[0,1,2].filter(i=>i!==index);
    const p=minus(jc(1),w[index]), inverse=reciprocal(p);
    const u=product(normedSqrt(product(w[index],w[j])),inverse);
    const v=product(normedSqrt(product(w[index],w[k])),inverse);
    const offset=plus(scaled(minus(inverse,jc(1)),mu),d);
    const sum=plus(u,v), ell=minus(scaled(sum,sub(one,mu)),offset);
    assert(ell.value[1]<1&&minus(ell,sum).value[1]<0);
    const ellU=minus(ell,u),ellV=minus(ell,v);
    const moment=n=>{
        const both=quotient(minus(minus(positivePower(ell,n+2),positivePower(ellU,n+2)),positivePower(ellV,n+2)),scaled(product(u,v),point((n+1)*(n+2))));
        const single=scaled(plus(quotient(positivePower(ellU,n+1),v),quotient(positivePower(ellV,n+1),u)),rat(1,n+1));
        return plus(scaled(both,square(q)),scaled(single,mul(q,S)));
    };
    const J2=moment(2), J3=moment(3);
    const M=plus(scaled(J3,mul(q,rat(1,3))),scaled(J2,S)), Cclip=scaled(J3,mul(q,rat(1,6)));
    const m=plus(jc(mu),offset), C0=plus(jc(variance),scaled(m,mu)), H0=plus(scaled(inverse,variance),power(m,2));
    const F0=plus(jc(square(mu)),scaled(p,variance));
    const C=plus(C0,Cclip), H=minus(H0,M);
    const numerator=minus(plus(plus(product(F0,M),scaled(product(C0,Cclip),two)),power(Cclip,2)),scaled(product(p,power(d,2)),variance));
    return {premium:quotient(numerator,H), C, H, offset};
}
function profiledCurvature(row){
    const h=row.premium.dd;
    const denominator=mul(point(-1),h[5]);
    return [add(h[0],div(square(h[2]),denominator)),add(h[1],div(mul(h[2],h[4]),denominator)),add(h[3],div(square(h[4]),denominator))];
}
const pow=(x,n)=>Array(n).fill(x).reduce(mul,one);
const positive=x=>x.map(y=>Math.max(0,y));
const negate=x=>[-x[1],-x[0]];
const clipPower=(x,n)=>positive(pow(positive(x),n));
function shape(q,w1,w3,index){
    const w=[w1,sub(sub(one,w1),w3),w3],[j,k]=[0,1,2].filter(i=>i!==index);
    const p=sub(one,w[index]),mu=mul(q,rat(1,2)),S=sub(one,q);
    const u=div(sqrt(mul(w[index],w[j])),p),v=div(sqrt(mul(w[index],w[k])),p);
    const variance=mul(q,sub(rat(1,3),mul(q,rat(1,4))));
    const beta0=mul(mu,sub(div(one,p),one));
    return {q,S,mu,p,u,v,variance,beta0};
}
function profileEnclosure({q,S,mu,p,u,v,variance,beta0},shift){
    const beta=add(beta0,shift), sum=add(u,v), ell=sub(mul(sub(one,mu),sum),beta);
    assert(ell[1]<1&&sub(ell,sum)[1]<0);
    const J=n=>{
        const um=clipPower(sub(ell,u),n+2),vm=clipPower(sub(ell,v),n+2);
        const joint=div(positive(sub(sub(clipPower(ell,n+2),um),vm)),mul(point((n+1)*(n+2)),mul(u,v)));
        const single=div(add(div(clipPower(sub(ell,u),n+1),v),div(clipPower(sub(ell,v),n+1),u)),point(n+1));
        return add(mul(square(q),joint),mul(mul(q,S),single));
    };
    const J2=J(2),J3=J(3),J1=J(1);
    const M=add(mul(mul(q,rat(1,3)),J3),mul(S,J2)),N=mul(mul(q,rat(1,6)),J3);
    const m=add(mu,beta), C0=add(variance,mul(mu,m)), H0=add(div(variance,p),square(m));
    const C=add(C0,N), H=sub(H0,M), F0=add(square(mu),mul(p,variance));
    const halfDerivative=add(mul(mul(q,rat(1,2)),J2),mul(S,J1));
    const correction=add(add(mul(mu,M),mul(mul(mul(q,rat(1,2)),J2),H)),add(mul(m,N),mul(halfDerivative,C)));
    const sign=negate(add(mul(variance,shift),correction));
    // For the derivative sign bound use J_0<=1. Its atom correction is small in this chamber.
    const signSlopeUpper=add(negate(variance),add(add(mul(mul(q,J1),add(H,C)),mul(mu,halfDerivative)),mul(S,C)))[1];
    const numerator=sub(add(add(mul(F0,M),mul(two,mul(C0,N))),square(N)),mul(mul(variance,p),square(shift)));
    return {sign,signSlopeUpper,numerator,image:negate(div(correction,variance))};
}
function profileRoot(data){
    const lo=-.04,hi=0;
    if(profileEnclosure(data,point(lo)).sign[0]<=0||profileEnclosure(data,point(hi)).sign[1]>=0)return null;
    const outside=[[-data.beta0[1],lo]];
    for(let i=0;i<128&&outside.length;i++){
        const gamma=outside.pop();
        const result=profileEnclosure(data,gamma);
        if(result.sign[0]>0||result.numerator[1]<0)continue;
        const center=(gamma[0]+gamma[1])/2;
        if(gamma[1]-gamma[0]<=1/1048576)return null;
        outside.push([gamma[0],center],[center,gamma[1]]);
    }
    if(outside.length)return null;
    for(let i=0;i<8;i++){
        const slope=profileEnclosure(data,[lo+(hi-lo)*i/8,lo+(hi-lo)*(i+1)/8]).signSlopeUpper;
        if(slope>=0)return null;
    }
    let root=[lo,hi];
    for(let i=0;i<12;i++){
        const image=profileEnclosure(data,root).image;
        root=[Math.max(root[0],image[0]),Math.min(root[1],image[1])];
        assert(root[0]<=root[1]);
    }
    return root;
}
function checkProfile(q,w1,w3,index){
    const data=shape(q,w1,w3,index);
    // The shell comparison already encloses the unique interior profile root.
    let root=[-.04,0];
    for(let i=0;i<6;i++){
        const image=profileEnclosure(data,root).image;
        root=[Math.max(root[0],image[0]),Math.min(root[1],image[1])];
        assert(root[0]<=root[1]);
    }
    const bounded=rowPremium(q,w1,w3,root,index);
    if(bounded.premium.dd[5][1]>=0)return null;
    return {root,curvature:profiledCurvature(bounded),value:bounded.premium.value};
}

function splitCurveBox(box){
    const widths=box.map(([l,h],i)=>(h-l)*(i===0?1:2));
    const i=widths.indexOf(Math.max(...widths)),[l,h]=box[i],m=(l+h)/2;
    assert(l<m&&m<h);
    const left=box.slice(),right=box.slice();left[i]=[l,m];right[i]=[m,h];
    return [left,right];
}
function cover(activation,ceiling,curvature,maximum){
    const third=rat(1,3);
    const pending=[[activation,[third[0],ceiling[1]],[sub(one,mul(two,ceiling))[0],third[1]]]];
    // w_2=1-w_1-w_3. This is twice the strong concavity modulus
    // in the squared norm of the three null-square coordinates.
    const metric=[2,1,2].map(k=>mul(point(2*k),curvature));
    let checked=0,certified=0;
    while(pending.length&&checked<maximum){
        const box=pending.pop(),[act,w1,w3]=box;
        checked++;
        const w2=sub(sub(one,w1),w3);
        if(w2[0]>w1[1]||w2[1]<w3[0])continue;
        const rows=[0,1,2].map(i=>checkProfile(act,w1,w3,i));
        if(rows.every(Boolean)){
            const negCurvature=metric.map((z,k)=>negate(add(z,rows.map(row=>row.curvature[k]).reduce(add,zero))));
            const [a,b,c]=negCurvature;
            if(a[0]>0&&c[0]>0&&sub(mul(a,c),square(b))[0]>0){ certified++;continue; }
        }
        pending.push(...splitCurveBox(box));
    }
    return {checked,certified,open:pending.length,next:pending.at(-1)};
}
function shellRates([q,p,diff],radialSlope,shapeSlope){
    const mu=mul(q,rat(1,2)), S=sub(one,q), variance=mul(q,sub(rat(1,3),mul(q,rat(1,4))));
    const radius2=sub(div(one,p),one), sum2=sub(mul(two,radius2),square(diff)), sum=sqrt(sum2);
    const u=mul(rat(1,2),add(sum,diff)),v=mul(rat(1,2),sub(sum,diff));
    const uv=mul(rat(1,2),sub(radius2,square(diff))), beta0=mul(mu,radius2);
    const root=profileRoot({q,S,mu,p,u,v,variance,beta0});
    if(!root)return false;
    const offset=add(beta0,root), ell=sub(mul(sub(one,mu),sum),offset);
    if(ell[0]<=0||ell[1]>=Math.min(u[0],v[0]))return false;
    const coeff=n=>div(square(q),mul(point((n+1)*(n+2)),uv));
    const moment=n=>mul(coeff(n),pow(ell,n+2));
    const J2=moment(2),J3=moment(3);
    const M=add(mul(mul(q,rat(1,3)),J3),mul(S,J2)),N=mul(mul(q,rat(1,6)),J3);
    const m=add(mu,offset), C0=add(variance,mul(mu,m)), H0=add(div(variance,p),square(m));
    const ratio=div(add(C0,N),sub(H0,M));
    const term=(n,shape)=>mul(coeff(n),sub(mul(pow(ell,n+2),shape),
        div(mul(point(n+2),mul(sub(one,mu),pow(ell,n+1))),sum)));
    const rowDerivative=(t2,t3)=>add(mul(mul(ratio,add(one,ratio)),mul(q,mul(rat(1,3),t3))),mul(square(ratio),mul(S,t2)));
    const Jw2=term(2,div(one,uv)),Jw3=term(3,div(one,uv));
    const Jp2=div(term(2,div(rat(1,2),uv)),square(p)),Jp3=div(term(3,div(rat(1,2),uv)),square(p));
    // At fixed centered intercept, the affine second moment contains variance/p.
    // Differentiating C²/H contributes (C/H)² variance/p² to the radial slope.
    const affineSlope=mul(variance,square(div(ratio,p)));
    const dw=rowDerivative(Jw2,Jw3), dp=add(affineSlope,rowDerivative(Jp2,Jp3));
    return Math.max(-dw[0],dw[1])<shapeSlope[0]&&dp[0]>radialSlope[1];
}

function coverShell(activation,pSpan,offDifference,radialSlope,shapeSlope,maximum){
    const pending=[[activation,pSpan,[0,offDifference[1]]]];
    let checked=0,certified=0;
    while(pending.length&&checked<maximum){
        const box=pending.pop();checked++;
        if(shellRates(box,radialSlope,shapeSlope)){certified++;continue;}
        const widths=box.map(([l,h],i)=>(h-l)*[1,1,.15][i]);
        const i=widths.indexOf(Math.max(...widths)),[l,h]=box[i],m=(l+h)/2;
        assert(l<m&&m<h);
        const left=box.slice(),right=box.slice();left[i]=[l,m];right[i]=[m,h];pending.push(left,right);
    }
    return {checked,certified,open:pending.length,example:pending.at(-1)};
}
module.exports={rat,pow,profileRoot,profileEnclosure,variable,jc,scaled,plus,minus,product,
    reciprocal,quotient,power,normedSqrt,profiledCurvature};
if(require.main===module){
    const fixture=JSON.parse(readFileSync(process.argv[2],'utf8'));
    const activation=around(...fixture.activationRange), ceiling=rat(...fixture.maxNullSquare);
    const pSpan=[rat(...fixture.minEfficiency)[0],rat(...fixture.maxEfficiency)[1]];
    const shell=coverShell(activation,pSpan,rat(...fixture.maxOffDifference),rat(...fixture.radialSlope),
        rat(...fixture.shapeSlope),fixture.shellCellBudget);
    console.log('projected profile shell',JSON.stringify(shell));
    assert(shell.open===0,'Projected row shell cover is incomplete.');
    const curves=cover(activation,ceiling,rat(...fixture.curvature),fixture.curveCellBudget);
    console.log('projected profile curvature',JSON.stringify(curves));
    assert(curves.open===0,'Projected profile curvature cover is incomplete.');
}
