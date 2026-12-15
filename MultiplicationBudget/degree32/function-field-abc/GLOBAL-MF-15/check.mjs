// Exact checks on the three boundary parameterizations in J44AE, §3.
// Run node check.mjs. All interpolation and elimination is over F_65521.
import assert from 'node:assert/strict'
const p=65521
function mod(a){ assert(Number.isSafeInteger(a)); return (a%p+p)%p }
function pow(a,k){let z=1;for(;k;k>>=1,a=mod(a*a))if(k&1)z=mod(a*z);return z}
function inv(a){assert(mod(a));return pow(a,p-2)}
const list=(n,f)=>Array.from({length:n},(_,i)=>f(i))
const zero=n=>list(n,()=>0), sum=x=>x.reduce((a,b)=>a+b,0)
function norm(A){let i=A.length;while(i&&A[i-1]===0)i--;return A.slice(0,i)}
function div(A,B) {
  let R=norm(A),Q=zero(Math.max(0,R.length-B.length+1)), b=inv(B.at(-1))
  while(R.length>=B.length){
    let d=R.length-B.length,q=mod(R.at(-1)*b);Q[d]=q
    for(let j=0;j<B.length;j++)R[d+j]=mod(R[d+j]-q*B[j])
    R=norm(R)
  }
  return [Q,R]
}
function gcd(A,B){
  while(B.length)[A,B]=[B,div(A,B)[1]]
  if(A.length){const b=inv(A.at(-1));A=A.map(x=>mod(x*b))}
  return A
}
function interp(A) {
  let P=[]
  const diff=A.slice()
  for(let i=1;i<A.length;i++)for(let j=A.length-1;j>=i;j--)
    diff[j]=mod((diff[j]-diff[j-1])*inv(i))
  for(let i=A.length-1;i>=0;i--){
    P=list(P.length+1,j=>mod((P[j-1]||0)-i*(P[j]||0)+(j?0:diff[i])))
  }
  return norm(P)
}
function det(A){
  let R=A.map(a=>a.slice()),r=1
  for(let i=0;i<R.length;i++){
    let k=i;while(k<R.length&&!R[k][i])k++
    if(k===R.length)return 0
    if(k!==i){[R[i],R[k]]=[R[k],R[i]];r=-r}
    r=mod(r*R[i][i]);const b=inv(R[i][i])
    for(k=i+1;k<R.length;k++){
      let z=mod(R[k][i]*b)
      if(z)for(let j=i+1;j<R.length;j++)R[k][j]=mod(R[k][j]-z*R[i][j])
    }
  }
  return mod(r)
}
const slots=[...list(26,i=>30-i),3]
function evaluate(F,v) {
  let M=[...v.slice(0,15),0,1],x=M[14],y=M[13],z=M[11]
  const [q,j,a,b,n4,n2,n1,lam,L,K,s]=v.slice(15)
  const d=mod(x-a),f=mod(y-b),g=mod(z-a*f-b*d),m=mod(M[12]-a*d)
  const H6=mod(M[10]-b*f-d*m), H5=mod(M[9]-a*g-f*m), H3=mod(M[7]-g*m-a*H5-b*H6)
  const A=mod(x-2*a), B=mod(y-2*b), C=mod(z-2*a*y-2*b*x+6*a*b)
  const u=F>=3?0:F===0?0:L, w=F>=3?0:F===1?0:(F===0?L:K), D=F>=2?0:K
  const r=mod(D+(y-3*b)*u+(x-3*a)*w)
  const N=[0,n1,n2,mod(q*H3+j*C+r),n4,mod(q*H5+j*B+w),mod(q*H6+j*A+u),mod(q*g),j,mod(q*f),mod(q*d),0,q]
  const dir=F===3?{6:L,3:K}:F===4?{5:L,3:K}:F===2?{8:1,6:A,5:B,3:C}:{6:u,5:w,3:r}
  function sq(P,i){
    let t=0
    for(let k=Math.max(0,i-P.length+1);k<=Math.min(i,P.length-1);k++)t+=P[k]*P[i-k]
    return t
  }
  return slots.map(i=>mod(sq(M,i)-sq(N,i)+lam*(N[i]||0)+(F>=3?1:s)*(dir[i]||0)))
}
function jac(F,v){
  let cols=v.map((_,k)=>{
    let z=zero(slots.length)
    for(let j=0;j<=8;j++){
      let a=v.slice();a[k]=mod(v[k]+j)
      const c=j?mod((j%2?1:-1)*[1,8,28,56,70,56,28,8,1][j]*inv(j)):mod(-sum(list(8,i=>inv(i+1))))
      let b=evaluate(F,a)
      z=z.map((x,i)=>mod(x+c*b[i]))
    }
    return z
  })
  return slots.map((_,i)=>cols.map(c=>c[i]))
}
for(let F=3;F<=4;F++){
  const V=list(25,i=>mod((i+1)**2))
  const cuts=[F===3?5:6,7]
  const m=det(jac(F,V).filter((_,l)=>!cuts.includes(slots[l])))
  assert.equal(m,21592)
  console.log('extra chart',F,'omitted rows',cuts,'minor',m)
}
for(let F=0;F<3;F++){
  const w=[...list(15,i=>16-i),4,8,2,3,12,14,15,16,F===0?11:10,F===2?11:13,F===2?24:16]
  let line=w.map((n,i)=>[mod(pow(i+11,5)+17),...zero(n-1),mod(pow(i+7,3)+21)])
  let cuts=[3,5,6,8]
  const deg=cuts.map(i=>sum(slots.map(t=>32-t))-sum(w)-32+i)
  let vals=list(Math.max(...deg)+1,t=>{
    let v=line.map(P=>mod(P[0]+mod(P.at(-1)*pow(t,P.length-1))))
    let A=jac(F,v)
    return cuts.map(i=>det(A.filter((_,j)=>slots[j]!==i)))
  })
  let polys=cuts.map((_,i)=>interp(vals.map(z=>z[i])))
  const G=polys.reduce(gcd)
  assert.deepEqual(polys.map(P=>P.length-1),deg)
  assert.deepEqual(G,[1])
  console.log('F'+F,'degrees',deg,'gcd',G)
}
// Leading equations for a bounded mean with q approaching zero.
function E(d,f,j){
  const N={12:1,11:0,10:d,9:f,8:j,7:mod(2*d*f)}
  const sq=i=>mod(sum(Object.entries(N).map(([b,z])=>z*(N[i-b]||0))))
  for(let i=6;i>=1;i--)N[i]=mod(-inv(2)*sq(12+i))
  return [11,10,9].map(i=>mod(8*(sq(i)-N[i]*sq(12))))
}
// After d=1, z=j, v=f^2. Write v=l(z)/r(z).
const l=z=>mod(4-16*z-6*z*z),r=z=>mod(5*z+3)
function D(z,v){return [mod(-8*l(z)+8*v*r(z)),
  mod(40*z**3-80*z*z+16*z+v*(60*z*z+144*z+72)+50*v*v),
  mod(40*z**3+48*z*z-112*z+v*(120*z+88)-14*v*v)]}
const rems=[1,2].map(i=>interp(list(6,z=>{
  let v=mod(l(z)*inv(r(z)))
  return mod(r(z)**2*D(z,v)[i])
})))
assert.deepEqual(gcd(...rems),[1])
assert(rems.every(r=>r.length===6))
console.log('polys',rems,'gcd',gcd(...rems))
for(let j=0;j<=3;j++)for(let f=0;f<=5;f++){
  const [a,b,c]=D(j,f*f)
  assert.deepEqual(E(1,f,j),[mod(f*a),b,mod(f*c)])
}
assert.deepEqual(gcd([0,16,-80,40],[mod(-32),128,48]),[1])
console.log('f=0',gcd([0,16,-80,40],[mod(-32),128,48]))
