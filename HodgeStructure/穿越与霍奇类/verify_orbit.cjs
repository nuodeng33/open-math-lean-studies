// Independent checks of the signed node sum in notes 248-251, standard Node.js.
// No external data. Run node verify_orbit.cjs with assertions enabled.
// Exact modular tests. This does not verify topology, Chow pullback, or the general theorem.
"use strict";
function chk(b,m="check failed"){ if(!b)throw Error(m); }
const range = n => Array.from({length:n},(_,i)=>i);
const mod = (x,n) => (x%n+n)%n;
function prime(n){for(let i=2;i*i<=n;i++)if(n%i===0)return false;return n>=2}
let P=2521;while(!prime(P))P+=2520;
const f = x => mod(x,P), sum=A=>A.reduce((x,y)=>x+y,0), prod=A=>A.reduce((x,y)=>f(x*y),1);
function pow(x,n){n=mod(n,P-1);let s=1;for(;n;n>>=1,x=f(x*x))if(n&1)s=f(s*x);return s;}
let g=2;
for(;g<P;g++){let s=1,good=true;for(let j=1;j<P-1;j++){s=f(s*g);if(s===1){good=false;break;}}if(good)break;}
chk(g<P);
const z=(d,t=1)=>pow(g,(P-1)/d*mod(t,d));
function sqrt(x){for(let j=0;j<P;j++)if(f(j*j)===f(x))return j;throw Error("no root");}
const fac=n=>n<1?1:n*fac(n-1);
const bigfac=n=>n<1?1n:BigInt(n)*bigfac(n-1);
function sign(a){let v=1;for(let i=0;i<a.length;i++)for(let j=0;j<i;j++)if(a[i]<a[j])v=-v;return v;}
function rref(A,n){A=A.map(v=>v.slice());const piv=[];for(let j=0;j<n;j++){
 let r=piv.length,i=r;while(i<A.length&&f(A[i][j])===0)i++;if(i===A.length)continue;
 [A[i],A[r]]=[A[r],A[i]];let t=pow(A[r][j],-1);A[r]=A[r].map(x=>f(x*t));
 for(let i=0;i<A.length;i++)if(i!==r){let x=A[i][j];if(x)A[i]=A[i].map((y,k)=>f(y-x*A[r][k]));}
 piv.push(j);
}
return {A,piv};}
function kernel(A,n){let r=rref(A,n);return range(n).filter(j=>!r.piv.includes(j)).map(j=>{
 let b=range(n).map(k=>Number(j===k));for(let i=0;i<r.piv.length;i++)b[r.piv[i]]=f(-r.A[i][j]);return b;});}
const rank=A=>A.length===0?0:rref(A,A[0].length).piv.length;
function V(d){return prod(range(d).map(j=>prod(range(j).map(i=>f(z(d,j)-z(d,i))))));}
function elem(A){let a=range(A.length+1).map(i=>Number(i===0));for(let x of A)for(let j=A.length;j>=1;j--)a[j]=f(a[j]+x*a[j-1]);return a;}
function deriv(A,h){return A.map((x,j)=>f(x*elem(A.filter((_,i)=>i!==j))[h-1]));}
function L(w,b,u){
 let y=b.map(x=>z(w,x)), h=Math.floor(w/2);
 let rows=[range(w).map(()=>1)];for(let j=1;2*j<w;j++)rows.push(deriv(y,j));
 let K=kernel(rows,w);chk(K.length===h,"wrong vertical rank");
 if(w%2===0){
  let r=sqrt(-pow(w,-1)),v=deriv(y,h);
  K=K.map(a=>a.concat(f((u?-1:1)*r*f(sum(v.map((x,j)=>x*a[j]))))));
 }
 for(let i=0;i<h;i++)for(let j=0;j<=i;j++)chk(f(sum(K[i].map((x,k)=>x*K[j][k])))===0,"not isotropic");
 return K;
}
const cache=new Map();
function table(w){
 if(cache.has(w))return cache.get(w);
 let base=L(w,range(w),0),h=Math.floor(w/2);
 let Ls=[],N=w**(w-1);
 for(let q=0;q<N;q++){
  let t=q,b=range(w-1).map(()=>{let v=t%w;t=Math.floor(t/w);return v});b.push(mod(w*(w-1)/2-sum(b),w));
  let e=elem(b.map(j=>z(w,j)));
  if(e.slice(1,h+1).some(x=>x!==0))continue;
  chk(new Set(b).size===w,"extra tuple at this prime");
  const signs=[0,1].map(u=>{
    let trial=L(w,b,u),s=(-1)**(rank(base.concat(trial))-h);
    chk(s===sign(b)*(w%2===0&&u?-1:1),"wrong orientation");
    return s;
  });
  Ls.push({b,signs});
 }
 chk(Ls.length===fac(w),"missing permutations");cache.set(w,Ls);return Ls;
}
// Independent full lift enumeration for the small packets. No use of the lifting multiplicity in this check.
const rawMemo=new Map();
function raw(d,w,beta){
 let p=d/w, key=[d,w,beta].join();if(rawMemo.has(key))return rawMemo.get(key);
 if(d**(w-1)>2000000)return null;
 let N=0,S=0;
 for(let t=0;t<d**(w-1);t++){
  let n=t,b=[],s=0,expo=0,seen=0,ok=true;
  for(let j=0;j<w;j++){
   let v=j===w-1?mod(beta-s,d):n%d;n=Math.floor(n/d);s+=v;expo+=j*p*v;let r=v%w;
   if(seen&(1<<r)){ok=false;break}seen|=1<<r;b.push(r);
  }
  if(!ok)continue;
  N++;S=f(S+sign(b)*z(d,expo));
 }
 chk(N===fac(w)*p**(w-1),"lift sum count");chk(S===f(V(w)*pow(p,w-1)),"lift sum value");
 rawMemo.set(key,{N,S});return {N,S};
}
function complete(d,list){
 let multiplicity=range(d).map(i=>sum(list.map(([a,p])=>Number(i%p===a))));
 chk(multiplicity.every(n=>n<=1),"not disjoint");
 return list.concat(range(d).filter(i=>!multiplicity[i]).map(i=>[i,d]));
}
function grid(p,q,A,B){
 let d=2*p*q,rows=A.map(a=>[a%2?a+p:a,2*p]),cols=B.map(b=>[b%2?b:b+q,2*q]);
 let edges=range(p*q).filter(i=>!A.includes(i%p)&&!B.includes(i%q)).map(i=>[i,p*q]);
 return complete(d,rows.concat(cols,edges));
}
function test(name,d,cover,primitive=false){
 let m=cover.length,n=(m-1)/2;chk(n>=2&&Number.isInteger(n));
 let rs=cover.flatMap(([a,p])=>range(d/p).map(j=>a+j*p));
 chk(rs.length===d&&new Set(rs).size===d&&Math.max(...rs)===d-1);
 if(primitive)for(let [a,p] of cover)for(let l=2;l<=p;l++)if(prime(l)&&p%l===0){
    let M=cover.filter(([b,q])=>p===q&&mod(a-b,p/l)===0).length;chk(M<l,"mergeable siblings");
 }
 let rho=0,L0=0,beta=0,base=0,signed=1,bcount=1n,rawCount=0,weightedResidue=0;
 for(let [a,p] of cover){
  let w=d/p;rho+=Number(w%2===0);L0+=Math.floor(w/2);
  let betaI=mod(base*w+w*(w-1)/2,d);base+=w;beta+=betaI;weightedResidue+=w*a;
  chk(z(d,betaI*p)===f((-1)**(w-1)));
  let T=table(w),lift=raw(d,w,betaI);if(lift)rawCount++;
  let count=bigfac(w)*BigInt(p)**BigInt(w-1);bcount*=count;
  let packet=prod([z(d,a*betaI),pow(p,w-1),V(w)]);
  for(let u of [0,1]){
   let S=0;
   for(let {b,signs} of T){
      let exponent=betaI*a+p*sum(b.map((v,j)=>j*v))+u*sum(range(w).map(j=>a+j*p));
      S=f(S+signs[u]*z(d,exponent));
   }
   chk(f(S*pow(p,w-1))===f(packet*z(d,w*a*u)),"packet character");
  }
  signed=f(signed*packet);
 }
 chk(z(d,beta)===f((-1)**(d-1)));chk(weightedResidue%d===0);chk((d+rho-m)/2===L0);
 let delta=V(d);chk(delta!==0&&signed!==0);chk(z(d,d*(d-1)/2)===f((-1)**rho));
 console.log(JSON.stringify({name,d,m,n,rho,L:L0,ambientN:(d+rho-1)/2,N_b:bcount.toString(),packetScalar:signed,Vd:delta,rawCount,cover}));
}
console.log(JSON.stringify({P,g}));
test("186-pinwheel",30,complete(30,[[0,6],[2,6],[1,10],[3,10],[5,10],[7,10],[4,15]]),true);
test("three shared",30,grid(3,5,[0,2],[1,3]),true);
test("nine shared",70,grid(5,7,[0,1],[0,1,2,3]),true);
test("middle derivative",12,[[0,3],[1,3],[2,6],[5,12],[11,12]]);
test("nonprimitive",18,[[0,3],[1,3],[2,9],[5,9],[8,9]]);
test("odd",9,[[0,3],[1,9],[2,9],[4,9],[5,9],[7,9],[8,9]]);
console.log("PASS");
// Negative control. Erasing an even packet's permutation signs kills its Fourier coefficient.
for(let w of [2,4,6]){
  let data=table(w),wrong=f(sum(data.map(({b})=>z(w,sum(b.map((v,j)=>j*v))))));
  chk(wrong===0);chk(f(sum(data.map(({b,signs})=>signs[0]*z(w,sum(b.map((v,j)=>j*v))))))===V(w));
  for(let {b,signs} of data)chk(signs[0]===-signs[1],"central-sign negative control failed");
}
function defect(p,q,r,s,l){
 let I=p-r,J=q-s,H=2*p*q-q*r-p*s-2*l;
 return bigfac(p-1)*bigfac(q-1)*bigfac(I*J)*bigfac(H)/(bigfac(I)*bigfac(J)*bigfac(I*J-l));
}
for(let t of [[3,5,2,4,1],[3,5,2,2,3],[5,7,2,4,9]]){
 console.log("EDCS",t.join(","),String(defect(...t)));
}
console.log("negative controls PASS");

// Direct unprojected local vector. Choose each packet as a subset of {0,...,d-1}
// and order its entries increasingly. All internal orderings give the same sign,
// so this computes R = raw local vector / prod w_i!, with G/K coordinates.
const GCD=(a,b)=>b===0?a:GCD(b,a%b);
function rawOrbit(name,d,ww){
 const g0=ww.reduce(GCD),m=ww.length,p=ww.map(w=>d/w),L=d/g0;
 let H=prodInt(p)/L/L,G=d**(m-2)*g0,K=prodInt(ww)/g0,T=ww.reduce((z,w,i)=>z*p[i]**(w-1),1);
 chk(G===H*K,"wrong folded order");
 function prodInt(A){return A.reduce((a,b)=>a*b,1);}
 function canon(u){
  let key=Infinity;for(let t=0;t<L;t++){let a=0;for(let i=0;i<m;i++)a=a*p[i]+mod(u[i]+t,p[i]);key=Math.min(key,a);}
  return key;
 }
 let R=new Map(), beta=[],start=0;
 for(let w of ww){beta.push(start*w+w*(w-1)/2);start+=w;}
 function partition(i,free,u,full,s){
  if(i===m){
    chk(full.length===d);chk(mod(sum(ww.map((w,j)=>w*u[j])),d)===0);
    let key=canon(u);let slot=R.get(key)||{x:u,val:0};
    slot.val+=s*sign(full);R.set(key,slot);return;
  }
  let w=ww[i], by=range(w).map(j=>free.filter(x=>x%w===j));
  if(by.some(a=>a.length===0))return;
  function next(j,c){
    if(j<w){for(let x of by[j]) next(j+1,c.concat(x));return;}
    c.sort((a,b)=>a-b);let e=mod(sum(c)-beta[i],d)/w;chk(Number.isInteger(e));
    let a=sign(c.map(x=>mod(x-e,w)))*(w%2===0?(-1)**e:1);
    partition(i+1,free.filter(x=>!c.includes(x)),u.concat(e),full.concat(c),s*a);
  }
  next(0,[]);
 }
 partition(0,range(d),[],[],1);
 // Each folded node appears L times among the X exponents modulo p before global translation.
 for(let a of R.values()){chk(a.val%L===0,"bad integral quotient");a.val/=L;}
 let sq=0,max=0;for(let a of R.values()){sq+=a.val*a.val;max=Math.max(max,Math.abs(a.val));}
 let charSet=new Set();
 function nextC(i,taken,u){
   if(i===m){
     chk(taken.size===d);let key=canon(u);if(charSet.has(key))return;
     charSet.add(key);let plus=0,minus=0;
     for(let {x,val} of R.values()){
       let phase=sum(x.map((v,j)=>v*u[j]*ww[j]));
       plus=f(plus+val*z(d,phase));minus=f(minus+val*z(d,-phase));
     }
     chk(f(plus*minus)===f(H*T)&&plus!==0,"Fourier norm mismatch");return;
   }
   for(let a=0;a<p[i];a++){
     let I=range(ww[i]).map(j=>a+j*p[i]);if(I.some(x=>taken.has(x)))continue;
     nextC(i+1,new Set([...taken,...I]),u.concat(a));
   }
 }
 nextC(0,new Set(),[]);
 chk(Number.isSafeInteger(H*T) && Number.isSafeInteger(sq));
 chk(sq===T*charSet.size,"Parseval mismatch");
 console.log(JSON.stringify({name,G,K,H,T,delta:charSet.size,sq,max}));
}
rawOrbit("Schoen5",5,[1,1,1,1,1]);
rawOrbit("double6",6,[2,1,1,1,1]);
rawOrbit("odd9",9,[3,1,1,1,1,1,1]);
rawOrbit("center10",10,[2,2,2,2,2]);
rawOrbit("double4+4+2",12,[4,4,2,1,1]);
console.log("RAW PASS");
