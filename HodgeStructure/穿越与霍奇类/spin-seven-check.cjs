// Standalone exact-integer audit of main 520, 557, 558, 560 and 561.
// W exterior coordinates in each pair are x,y,u,v, X,Y,U,V.
// All products below have tiny entries. No floating approximation.
'use strict'
const assert=require('node:assert/strict')
const row=(n,f)=>Array.from({length:n},(_,i)=>f(i))
const mat=(n,f)=>row(n,i=>row(n,j=>f(i,j)))
const zero=()=>mat(8,()=>0)
const tr=A=>mat(A.length,(i,j)=>A[j][i])
const mul=(A,B)=>mat(A.length,(i,j)=>A[i].reduce((s,x,k)=>s+x*B[k][j],0))
const add=(A,B)=>mat(A.length,(i,j)=>A[i][j]+B[i][j])
const scale=(c,A)=>mat(A.length,(i,j)=>c*A[i][j])
const minus=(A,B)=>add(A,scale(-1,B))
const id=mat(8,(i,j)=>+(i===j))
const pair=(i,j)=>mat(8,(p,q)=>+(i===p&&j===q)-+(i===q&&j===p))
const sum=as=>as.reduce(add,zero())
const wt=x=>x?1+wt(x&(x-1)):0
const p=[1,3,1023,0,1,3],z=[1,2,0,1,2,4]
function matrices(high) {
  // Bit 2 orders these blocks. Put the even-weight block first.
  const positions=row(8,i=> 8*high+((wt(high)%2)^(i>>2))*4+[0,3,2,1][i%4])
  const signs=row(8,i=>i%4===3?-1:1)
  const G=p.map((a,k)=>mat(8,(i,j)=>positions[j]===(positions[i]^z[k])?
    (-1)**wt(positions[i]&a)*signs[i]*signs[j]:0))
  const J=scale(-1,mul(G[0],G[1]))
  return [J,...G.map(g=>mul(g,J))]
}
const forms=a=>[
  add(pair(a,a+1),pair(a+2,a+3)),
  minus(pair(a,a+2),pair(a+1,a+3)),
  add(pair(a,a+3),pair(a+1,a+2)),
  minus(pair(a,a+1),pair(a+2,a+3)),
  add(pair(a,a+2),pair(a+1,a+3)),
  minus(pair(a,a+3),pair(a+1,a+2))]
const Q=sum([pair(0,5),pair(4,1),pair(7,2),pair(3,6)])
const P=[...forms(0).map((q,i)=>add(q,scale(i===3?-1:1,forms(4)[i]))),Q]
const equal=(A,B)=>assert.equal(JSON.stringify(A),JSON.stringify(B))
for(let h=0; h<128; h++)equal(matrices(h),P)
const sg=[1,1,1,-1,-1,-1,-1]
const dual=P.map((A,i)=>scale(-sg[i],A))
for(let a=0;a<7;a++)for(let b=0;b<7;b++){
  equal(add(mul(P[a],dual[b]),mul(P[b],dual[a])),scale(a===b?2*sg[a]:0,id))
  if(a>=b)continue
  const gen=mul(P[a],dual[b])
  for(let k=0;k<7;k++){
    const pred=minus(scale(k===b?2*sg[b]:0,P[a]),scale(k===a?2*sg[a]:0,P[b]))
    equal(add(mul(gen,P[k]),mul(P[k],tr(gen))),pred)
  }
}
const four=[]
for(let i=0;i<8;i++)for(let j=i+1;j<8;j++)for(let k=j+1;k<8;k++)
 for(let l=k+1;l<8;l++)four.push([i,j,k,l])
const sq=(A,[i,j,k,l])=>2*(A[i][j]*A[k][l]-A[i][k]*A[j][l]+A[i][l]*A[j][k])
for(const I of four){
  const twiceOmega=P.reduce((s,A,i)=>s+sg[i]*sq(A,I),0)
  const vols=+(I[3]<4)+ +(I[0]>=4)
  assert.equal(twiceOmega,12*vols-3*sq(Q,I))
}
// Fourier on C by -int_C z * c1(Poincare)^2 / 2.
const pairs=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]]
const pclass=sum([pair(0,5),pair(4,1),pair(2,7),pair(6,3)])
function D(A){
  return sum(pairs.map(([u,v])=>{
    const c=pairs.reduce((s,[i,j])=>{
      const [k,l]=[0,1,2,3].filter(k=>k!==i&&k!==j)
      return s-(-1)**(i+j-1)*A[i][j]*sq(pclass,[k,l,u+4,v+4])/2
    },0)
    return scale(c,pair(u+4,v+4))
  }))
}
for(let j=0;j<6;j++){
  equal(D(forms(0)[j]),scale(j===0?1:-1,forms(4)[j]))
}
const nu=mat(8,(i,j)=>i===j?(i<4?1:i<6?2:-2):0)
equal(mul(mul(nu,pclass),nu),scale(2,Q))
for(let j=0;j<6;j++)equal(mul(mul(nu,D(forms(0)[j])),nu),scale(j===3?-4:4,forms(4)[j]))
const G=mul(Q,scale(-1,P[0]))
equal(mul(G,G),id)
equal(G,tr(G))
assert.equal(G.reduce((s,row,i)=>s+row[i],0),0)
console.log("OK 128 paired blocks, 21 x 7 spin identities, 70 four-form entries, FM and slope signs")
