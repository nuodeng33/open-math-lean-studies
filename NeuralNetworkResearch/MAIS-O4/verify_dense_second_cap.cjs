"use strict";

// Dense row gain bounds, null-vector comparison, and exact four-line trial.
const assert = require("node:assert/strict");
const {point,add,sub,mul,div,square} = require("./verify_four_line_global_localization.cjs");
const zero=point(0), one=point(1), two=point(2), quarter=point(.25), half=point(.5);
const scale=(x,c)=>mul(x,point(c)), rational=(n,d)=>div(point(n),point(d));
const maxabs=x=>Math.max(Math.abs(x[0]),Math.abs(x[1]));
const checkCoherence=process.argv.includes("--coherence");
const v=rational(1,12), third=rational(1,3);
const cutoff=checkCoherence?rational(243740,1e9):rational(272,1000000);
const allowance=rational(6,1000000), pad=rational(4,1000000)[1], weak=allowance[1];
const pos=x=>x.map(e=>Math.max(0,e)), cube=x=>mul(square(x),x), pow5=x=>mul(square(square(x)),x);

const S=Array.from({length:8},(_,m)=>[m&1,(m>>1)&1,(m>>2)&1]);
const count=S.map(a=>a.reduce((x,y)=>x+y,0));
const sign=count.map(x=>x%2===0?-1:1);
const minimumCoefficient=rational(3,400);
const variableIndices=[0,1,3];
function weakMoments(x,y,T) {
  const coeff=[x,y,one], A=x;
  const den=scale(mul(x,y),60), au=div(one,A);
  const log=[div(one,x),div(one,y),zero];
  let N=zero,NX=zero,NG=[zero,zero,zero],NXG=[zero,zero,zero];
  for(let m=0;m<8;m++){
    const bits=S[m],G=[bits[0],bits[1],bits[2],-1];
    let U=scale(T,-1);
    for(let j=0;j<3;j++)if(bits[j])U=add(U,coeff[j]);
    if(U[1]<=0)continue;
    U=pos(U);
    const s2=square(U),s3=mul(s2,U),s4=square(s2),s5=mul(s4,U);
    const sg=sign[m];
    N=add(N,scale(s5,sg));
    if(bits[0]) NX=add(NX,scale(s4,5*sg));
    for(let j=0;j<3;j++){
      const v=G[variableIndices[j]];
      if(v){
        NG[j]=add(NG[j],scale(s4,v*5*sg));
        if(bits[0])NXG[j]=add(NXG[j],scale(s3,v*20*sg));
      }
    }
  }
  const drift=sub(NX,mul(N,au));
  const H=pos(div(N,den)),C=pos(div(drift,scale(den,2)));
  const h=NG.map((z,j)=>div(sub(z,mul(N,log[j])),den));
  const c=NXG.map((z,j)=>{
     let v=sub(sub(z,mul(NG[j],au)),mul(drift,log[j]));
     if(j===0)v=add(v,mul(N,square(au)));
     return div(v,scale(den,2));
  });
  return [H,C,h,c];
}
function weakTarget(x,y,includeH){
  const d=add(add(one,square(x)),square(y)), a=x, a2=square(x);
  const k=[one,zero], ds=[scale(x,2),scale(y,2)];
  const d2=square(d);
  const T=add(add(quarter,allowance),mul(v,div(a2,d)));
  const grad=k.map((z,i)=>mul(v,sub(div(scale(mul(a,z),2),d),div(mul(a2,ds[i]),d2))));
  if(!includeH)return [T,[...grad,zero]];
  const d3=mul(d2,d);
  const H=k.map((u,i)=>k.map((v,j)=>{
      let s=scale(div(mul(u,v),d),2);
      s=sub(s,scale(div(mul(a,add(mul(u,ds[j]),mul(v,ds[i]))),d2),2));
      if(i===j)s=sub(s,scale(div(a2,d2),2));
      s=add(s,scale(div(mul(a2,mul(ds[i],ds[j])),d3),2));
      return mul(v,s);
  }));
  return H;
}
function rejectsWeakBox(box){
    const [X,Y,B]=box;
    if(B[0]>=sub(add(add(one,X),Y),point(.25))[1])return true;
    const center=box.map(x=>point((x[0]+x[1])/2));
    const r=box.map((x,i)=>point(maxabs(sub(x,center[i]))));
    const D=g=>g.reduce((sum,v,i)=>add(sum,scale(r[i],maxabs(v))),zero);
    const [H,C,h,c]=weakMoments(...center),[T,t]=weakTarget(center[0],center[1],false);
    const M=sub(mul(T,H),square(C));
    const grad=h.map((v,i)=>sub(add(mul(t[i],H),mul(T,v)),scale(mul(C,c[i]),2)));
    const linear=sub(M,D(grad));
    if(linear[0]<=0)return false;
    const TH=weakTarget(X,Y,true);
    let ET=zero;
    for(let i=0;i<2;i++)for(let j=0;j<2;j++)ET=add(ET,scale(mul(r[i],r[j]),maxabs(TH[i][j])*.5));
    const dMean=add(scale(add(r[0],r[1]),.5),r[2]);
    const dVar=mul(v,add(square(r[0]),square(r[1])));
    const EC=scale(add(square(dMean),dVar),.5);
    const penalty=add(add(mul(H,ET),mul(add(D(t),ET),D(h))),add(scale(mul(C,EC),2),square(add(D(c),EC))));
    return linear[0]>penalty[1];
}
function checkWeakTarget(){
    assert(div(square(minimumCoefficient),point(12))[1] < allowance[0]);
    let stack=[[[minimumCoefficient[0],1],[minimumCoefficient[0],1],[0,3]]], n=0;
    while(stack.length){
        const box=stack.pop();
        n++;
        if(rejectsWeakBox(box))continue;
        const ws=box.map((x,i)=>(x[1]-x[0])*(i===2?1/(.6+x[0]):1));
        const d=ws.indexOf(Math.max(...ws)), mid=(box[d][0]+box[d][1])/2;
        assert(box[d][0]<mid && mid<box[d][1]);
        const l=box.slice(), r=box.slice();
        l[d]=[box[d][0],mid]; r[d]=[mid,box[d][1]];
        stack.push(l,r);
    }
    return n;
}

function sqpos(x){
    if(x[1]<=0)return zero;
    const scale=16*Number.EPSILON*Math.max(1,x[1]);
    const lo=Math.sqrt(Math.max(0,x[0]-scale)),hi=Math.sqrt(x[1]+scale);
    assert((lo===0||square(point(lo))[1]<=x[0])&&square(point(hi))[0]>=x[1]);
    return [lo,hi];
}
const bins=500;
const P0=Array.from({length:bins},(_,i)=>[rational(i,bins)[0],rational(i+1,bins)[1]]);
const cache=new Map();
let rowBoxes=0;

function rowGeometry(i,j) {
    const p=[Math.max(P0[i][0],third[0]),P0[i][1]];
    const s=pos(sub(div(one,p),one)), b0=scale(s,.5), G=add(quarter,mul(v,p));
    const d=rational(j,200), d2=square(d);
    const uv=scale(sub(s,d2),.5);
    const tau=sqpos(sub(scale(s,2),d2));
    return {p,b0,G,d,tau,uv};
}

function upper(g,E) {
    const {p,b0,G,d,tau,uv}=g;
    assert(uv[0]>0);
    const b=pos(add(b0,E));
    const C0=add(third,scale(b,.5));
    const H0=add(add(square(add(b,half)),v),mul(b0,rational(1,6)));
    const A=pos(sub(scale(tau,.5),b)), C=pos(sub(scale(d,.5),b));
    // Tail bound includes the subtraction for the smaller off coefficient.
    const B=pos(div(sub(pow5(A),pow5(C)),scale(uv,60)));
    const H=sub(H0,B);
    if(H[0]<=0)return Infinity;
    const num=sub(add(mul(B,add(G,C0)),scale(square(B),.25)),mul(mul(v,p),square(E)));
    return div(num,H)[1];
}

function rowProfile(i,j) {
    if(P0[i][1] <= third[0])return weak;
    if(i===bins-1){
       assert(j===0);
       // Equalized x<=.032, B<=x³/60, H>=1/3−B,
       // and G+C_aff<=1/3+1/3+.032/2 in the clipped chamber.
       const X=rational(32,1000), bound=div(cube(X),point(60));
       const top=add(mul(bound,add(scale(third,2),scale(X,.5))),scale(square(bound),.25));
       assert(div(top,sub(third,bound))[1] < rational(2,1000000)[0]);
       assert(scale(pos(sub(div(one,[P0[i][0],1]),one)),.5)[1]<square(X)[0]);
       return rational(2,1000000)[1];
    }
    const key=i*1000+j;
    if(cache.has(key))return cache.get(key);
    const g=rowGeometry(i,j);
    const lo=-g.b0[1], hi=sub(scale(g.tau,.5),g.b0)[1];
    if(hi<lo)throw Error("invalid clipped chamber");
    const a=(g.p[0]+g.p[1])/2,s=1/a-1,b0=s/2, G=.25+a/12,d=j/200,tau=Math.sqrt(2*s-d*d),uv=(s-d*d)/2;
    let l=-b0,r=tau/2-b0,peak=0;
    const f=e=>{
       const b=b0+e,B=(Math.max(0,tau/2-b)**5-Math.max(0,d/2-b)**5)/(60*uv),
             H0=(.5+b)**2+(1+s)/12,C0=1/3+b/2;
       return (B*(G+C0)+B*B/4-a*e*e/12)/(H0-B);
    };
    for(let j=0;j<28;j++){
       const p=(2*l+r)/3,q=(l+2*r)/3,L=f(p),R=f(q);
       peak=Math.max(peak,L,R);
       if(L<R)l=p;else r=q;
    }
    const ceiling=add(point(peak),point(pad))[1];
    let verified=0, stk=[[lo,hi]];
    while(stk.length){
       const b=stk.pop(),a=upper(g,b);rowBoxes++;
       if(a<=ceiling || b[1]-b[0]<=2**-15){
          verified=Math.max(verified,a);
          continue;
       }
       const m=(b[0]+b[1])/2;
       stk.push([b[0],m],[m,b[1]]);
    }
    assert(Number.isFinite(verified));
    if(i<=(bins-1)/2)verified=Math.max(verified,weak);
    cache.set(key,verified);
    return verified;
}

function minImbalance(i,t,j,D){
    const other=pos(sub(one,point(P0[j][0])));
    const low=pos(sub(sub(one,point(P0[i][1])),D));
    const m=pos(sub(sqpos(low),sqpos(other)));
    const sh=add(point(P0[t][1]),D);
    const z=sqpos(pos(sub(one,sh)));
    const difference=sub(div(mul(m,z),sh),div(sqpos(scale(D,2)),point(P0[t][0])));
    let step=Math.floor(Math.max(0,scale(difference,200)[0]));
    while(step>0&&rowGeometry(t,step).uv[0]<=0)step--;
    return step;
}
function sumBound(a){return add(add(point(a[0]),point(a[1])),point(a[2]));}

function coherenceBound(ids, deficiency){
    const s=ids.map(i=>[P0[i][0],add(point(P0[i][1]),point(deficiency))[1]]);
    const w=s.map(x=>sub(one,x));
    const sumSquares=s.reduce((total,x)=>add(total,square(x)),zero);
    const product=w.reduce((total,x)=>mul(total,x),one);
    const denominator=add(sumSquares,sqpos(sub(square(sumSquares),scale(product,48))));
    const overlap=div(scale(product,6),denominator);
    const distortion=sqpos(div(point(deficiency),scale(overlap,4)));
    const h=div(distortion,sub(one,distortion));
    const caps=[[0,1],[0,2],[1,2]].map(([i,j])=>{
        const cosine=sqpos(div(mul(w[i],w[j]),mul(s[i],s[j])));
        return div(add(cosine,h),sub(one,h))[1];
    });
    return Math.max(...caps);
}

function checkThreeFeatureFloor(){
    const eq=Array.from({length:bins},(_,i)=>rowProfile(i,0));
    const maximum=Math.max(...eq), Dmax=scale(sub(scale(point(maximum),3),cutoff),12)[1];
    let seen=0, investigated=0;
    let surviving=0, maxCoherence=0, maxDeficiency=0;
    for(let i=0;i<bins;i++)for(let j=i;j<bins;j++){
        // p_i in bin i is at least i/bins and at most (i+1)/bins.
        // Allow extra indices before the actual interval sum test.
        const k0=Math.max(j,Math.floor(scale(sub(two,point(Dmax)),bins)[0])-i-j-4);
        const k1=Math.min(bins-1,2*bins-i-j+1);
        for(let k=k0;k<=k1;k++){
            seen++;
            const ids=[i,j,k], P=add(add(P0[i],P0[j]),P0[k]);
            if(P[0]>2 || P[1]<sub(two,point(Dmax))[0])continue;
            const needed=add(cutoff,mul(v,pos(sub(two,P))));
            const e=ids.map(u=>eq[u]);
            let upper=sumBound(e);
            if(upper[1]<needed[0])continue;
            investigated++;
            for(let pass=0;pass<3;pass++){
                const D=pos(scale(sub(upper,cutoff),12));
                for(let t=1;t<3;t++){
                    const r=ids[t];
                    if(P0[r][0]<=.5)continue;
                    const h=minImbalance(i,r,ids[3-t],D);
                    if(h!==0)e[t]=Math.min(e[t],rowProfile(r,h));
                }
                upper=sumBound(e);
                if(upper[1]<needed[0])break;
            }
            if(upper[1]<needed[0])continue;
            assert(checkCoherence,JSON.stringify({ids,upper,needed}));
            const deficiency=Math.min(scale(sub(point(upper[1]),cutoff),12)[1],sub(two,point(P[0]))[1]);
            assert(deficiency<rational(407,1e6)[0]);
            assert(P0[k][1]<rational(881,1000)[0]);
            surviving++;
            maxDeficiency=Math.max(maxDeficiency,deficiency);
            maxCoherence=Math.max(maxCoherence,coherenceBound(ids,deficiency));
        }
    }
    if(checkCoherence){
        assert(surviving>0 && maxCoherence<rational(771,1000)[0]);
        return {seen,investigated,surviving,rowBoxes,profiles:cache.size,maxDeficiency,maxCoherence};
    }
    return {seen,investigated,rowBoxes,profiles:cache.size};
}

// The coefficient on the own input, if active, is first in the list.
// Other signs have been made positive by reflecting active uniforms.
function conditionalLoss(coeffs,bias,hasOwn){
    const n=coeffs.length, degree=n+2;
    const denominator=coeffs.reduce(mul,point([1,3,12,60][n]));
    let squareMoment=zero, ownDerivative=zero;
    for(let mask=0;mask<2**n;mask++){
        let vertex=bias, count=0;
        for(let j=0;j<n;j++)if(mask>>j&1){
            vertex=add(vertex,coeffs[j]);
            count++;
        }
        const z=pos(vertex), sign=(n-count)%2?-1:1;
        let power=one;
        for(let j=0;j<degree-1;j++)power=mul(power,z);
        squareMoment=add(squareMoment,scale(mul(power,z),sign));
        if(hasOwn && (mask&1)){
            ownDerivative=add(ownDerivative,scale(power,sign*degree));
        }
    }
    const H=div(squareMoment,denominator);
    if(!hasOwn)return H;
    const derivative=div(sub(ownDerivative,div(squareMoment,coeffs[0])),denominator);
    return add(third,sub(H,derivative));
}

function trialPolynomial(a,b,g,e){
    const rows=[[a,g,zero,scale(g,-1)],[g,b,g,zero],
                [zero,g,a,g],[scale(g,-1),zero,g,b]];
    const biases=rows.map((row,i)=>sub(i%2===0?sub(half,e):half,
                                     scale(row.reduce(add,zero),.5)));
    const binomial=[[1],[1,1],[1,2,1],[1,3,3,1],[1,4,6,4,1]];
    const polynomial=Array.from({length:5},()=>zero);
    for(let mask=0;mask<16;mask++){
        const active=rows.map((_,j)=>j).filter(j=>(mask>>j)&1), k=active.length;
        let cost=zero;
        for(let i=0;i<4;i++){
            const own=active.includes(i), coeffs=own?[rows[i][i]]:[];
            let bias=biases[i];
            for(const j of active)if(j!==i){
                const g=rows[i][j];
                if(g[0]===0&&g[1]===0)continue;
                if(g[1]<0){
                    bias=add(bias,g);
                    coeffs.push(scale(g,-1));
                }else{
                    assert(g[0]>0);
                    coeffs.push(g);
                }
            }
            cost=add(cost,conditionalLoss(coeffs,bias,own));
        }
        for(let j=0;j<=k;j++){
            const s=j%2?-1:1;
            polynomial[4-k+j]=add(polynomial[4-k+j],scale(cost,s*binomial[k][j]));
        }
    }
    return polynomial;
}

function checkFourFeatureTrial(){
    const tau=rational(1013,1000), e=rational(1,500);
    const a=mul(tau,rational(9,11)), b=mul(tau,rational(2,11)), g=mul(tau,rational(3,11));
    const d=add(scale(sub(add(a,scale(g,2)),one),.5),e);
    assert(d[0]>0 && d[1]<Math.min(a[0],g[0]));
    assert(sub(add(b,scale(g,2)),one)[1]<0);
    const rowSaving=div(mul(add(a,one),pow5(d)),scale(mul(square(a),square(g)),60));
    const loss=add(add(rational(1,6),div(square(sub(tau,one)),point(6))),
      scale(sub(square(e),rowSaving),2));
    assert(loss[1]<sub(rational(1,6),cutoff)[0]);

    // Explicit positive-sparsity extension, in powers of S.
    const L=trialPolynomial(a,b,g,e);
    assert(L[0][0]<=loss[1] && loss[0]<=L[0][1]);
    const floor=sub(v,cutoff);
    const difference=[add(v,floor),sub(rational(1,6),scale(floor,3)),
                      sub(scale(floor,3),quarter),scale(floor,-1),zero]
                     .map((coefficient,j)=>sub(coefficient,L[j]));
    const limit=rational(1,1000000);
    let power=one, minimum=point(difference[0][0]);
    for(let j=1;j<difference.length;j++){
        power=mul(power,limit);
        minimum=add(minimum,mul(point(Math.min(0,difference[j][0])),power));
    }
    assert(minimum[0]>0);
    return {loss,positiveSGap:minimum[0]};
}

const weakBoxes=checkWeakTarget();
const three=checkThreeFeatureFloor();
if(checkCoherence){
    console.log("dense three-feature coherence:", {weakBoxes,three});
}else{
    const trial=checkFourFeatureTrial();
    console.log("dense second cap:", {weakBoxes,three,trial});
}
