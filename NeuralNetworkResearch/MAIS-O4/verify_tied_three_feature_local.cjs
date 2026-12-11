"use strict";

// Local curvature in null ratios, centered biases, and projector perturbation diagonals.
const assert=require('node:assert/strict');
const {point,add,sub,mul,div,square}=require('./verify_four_line_global_localization.cjs');
const N=8, zero=point(0), one=point(1), two=point(2);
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
function hessian(box,q){
    const S=sub(one,q), mu=mul(q,rat(1,2)), nu=sub(div(q,point(3)),square(mu));
    const vars=box.map(variable), h=vars.slice(0,3), e=vars.slice(3,6), c=[vars[6],vars[7],constant(one)];
    const sq=c.map(x=>power(x,2)), denominator=sum(sq), inv=reciprocal(denominator);
    const a=h.map((x,i)=>plus(x,minus(constant(one),product(sq[i],inv))));
    const offH=[[],[],[]], g=[[],[],[]];
    for(let i=0;i<3;i++)for(let j=i+1;j<3;j++){
        const k=3-i-j, factor=product(c[i],c[j]);
        const numerator=minus(product(sq[k],h[k]),plus(product(sq[i],h[i]),product(sq[j],h[j])));
        offH[i][j]=offH[j][i]=quotient(numerator,scaled(factor,two));
        g[i][j]=g[j][i]=minus(product(factor,inv),offH[i][j]);
    }
    const affine=plus(scaled(sum([...h.map(x=>power(x,2)),...[offH[0][1],offH[0][2],offH[1][2]].map(x=>scaled(power(x,2),two))]),nu),sum(e.map(x=>power(x,2))));
    const saving=sum(a.map((own,i)=>{
        const [g1,g2]=g[i].filter(Boolean);
        const threshold=minus(plus(scaled(own,mu),scaled(plus(g1,g2),sub(one,mu))),plus(constant(mu),e[i]));
        assert(threshold.value[0]>0&&threshold.value[1]<Math.min(own.value[0],g1.value[0],g2.value[0]));
        const cross=product(g1,g2);
        const both=quotient(product(plus(own,constant(one)),power(threshold,5)),product(power(own,2),cross));
        const atom=quotient(power(threshold,4),cross);
        return plus(scaled(both,div(mul(square(q),q),point(60))),scaled(atom,div(mul(S,square(q)),point(12))));
    }));
    return minus(affine,saving).dd;
}

function positiveDefinite(entries){
    const matrix=Array.from({length:N},()=>Array(N));
    pairs.forEach(([i,j],k)=>matrix[i][j]=matrix[j][i]=entries[k]);
    for(let i=0;i<N;i++){
        const pivot=matrix[i][i];
        if(pivot[0]<=0)return false;
        for(let j=i+1;j<N;j++)for(let k=j;k<N;k++){
            const value=mul(matrix[j][i],matrix[k][i]);
            matrix[j][k]=matrix[k][j]=sub(matrix[j][k],div(value,pivot));
        }
    }
    return true;
}

function verifyTiedLocal(rectangle,activation,budget){
    const pending=[rectangle];
    const scaledWidth=[1,1,1,6,6,1,1,1];
    let checked=0;
    while(pending.length){
        assert(++checked<=budget,'local Hessian cover budget');
        const box=pending.pop();
        if(positiveDefinite(hessian(box,activation)))continue;
        const widths=box.map(([lo,hi],i)=>(hi-lo)*scaledWidth[i]);
        const axis=widths.indexOf(Math.max(...widths));
        const [lo,hi]=box[axis], mid=(lo+hi)/2;
        assert(lo<mid&&mid<hi);
        const left=box.slice(),right=box.slice();
        left[axis]=[lo,mid];right[axis]=[mid,hi];
        pending.push(left,right);
    }
    return checked;
}

module.exports={verifyTiedLocal};
