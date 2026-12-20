# 上界：固定两列有限变换精确证书

### MI-01 fixed two-column finite perturbation
The assigned t=1/2 relaxed candidate failed globally necessary U69 (2), despite the 16 previously verified local/Schur/budget checks. I read §2 and compared its original sign and quantifiers. The real nonnegative two-column V′ is H′², so V′V′ᵀ=H′⁴. Because k²<uv the same map on A is positivity preserving (first congruence by the diagonal row scaling sqrt(u), sqrt(v), then attenuate the off-diagonal by k/sqrt(uv)). The map uses no extra column, and no spectral positive-part approximation. Hence the original U69 formula applies literally.

Write G=(tr H′⁵−tr A′⁵)/5 and cⱼ=u(V′₁ⱼ/aⱼ)²+v(V′₂ⱼ/bⱼ)²−2k(V′₁ⱼ/aⱼ)(V′₂ⱼ/bⱼ). The terms are exactly c₁=58463336747917/62662264402500 and c₂=27569507881/22302720000; both are below 5/4. Thus the certificate does not need the relaxed Jⱼ or a prescribed loss ratio: (2) requires G≤Σ dⱼcⱼ≤Δ₁ max(c₁,c₂) for every feasible nonnegative split. Here G>3/20 and Δ₁ max(c₁,c₂)<3/80. The reverse gap is strictly >9/80. As all quantities are continuous for the explicit t-family (varying t near 1/2, keeping the positive weights and original rotation as in the previous note), the same strict exclusion persists near this instance; neither a width nor an exclusion of other data at t=1/2 is claimed.

### Exact replay
The native inline JavaScript computed each trace by tr(M⁵)=(tr M)⁵−5 det(M)(tr M)³+5 det(M)² tr M for a 2×2 matrix M, and weighted the two transformed pairing blocks by their original fifth-power masses. The pure-row blocks give Lβ(u⁵+v⁵)/2. No matrix roots or interval rounding needed; all nine assertions passed. Only decimal display is approximate.

```js

const F=(a,b=1)=>{a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero denominator");if(b<0n){a=-a;b=-b}let x=a<0n?-a:a,y=b;while(y){[x,y]=[y,x%y]}return [a/x,b/x]};
const A=(p,q)=>F(p[0]*q[1]+q[0]*p[1],p[1]*q[1]), N=p=>[-p[0],p[1]], S=(p,q)=>A(p,N(q)), M=(p,q)=>F(p[0]*q[0],p[1]*q[1]), V=(p,q)=>M(p,F(q[1],q[0])), P=(p,n)=>F(p[0]**BigInt(n),p[1]**BigInt(n)), add=(...x)=>x.reduce(A,F(0)), mul=(...x)=>x.reduce(M,F(1)), gt=(x,y=F(0))=>S(x,y)[0]>0n;
const u=F(1),v=F(2),k=F(7,5),t=F(1,2),r=F(1,100),L=F(33,32),beta=F(9,100),z=F(41,100),m1=F(1547,2500),m2=F(728,2500);
const trace5=([a,b,c])=>{const tr=A(a,b),dt=S(M(a,b),P(c,2));return add(P(tr,5),mul(F(-5),dt,P(tr,3)),mul(F(5),P(dt,2),tr));};
const mk=s=>[M(u,V(A(F(1),s),F(2))),M(v,V(A(F(1),s),F(2))),M(k,V(S(F(1),s),F(2)))];
const H=mk(t),Hsq=[A(P(H[0],2),P(H[2],2)),A(P(H[1],2),P(H[2],2)),M(H[2],A(H[0],H[1]))];
const CS=M(F(2),A(F(1),P(z,2))),v0=P(t,2);
const ar=[A(F(1),M(v0,z)),S(z,v0)], br=[S(F(1),M(v0,z)),A(z,v0)];
const c=ar.map((a,i)=>{const x=V(Hsq[i?2:0],a),y=V(Hsq[i?1:2],br[i]);return M(CS,add(M(u,P(x,2)),M(v,P(y,2)),mul(F(-2),k,x,y)));});
const TA=add(mul(L,beta,F(1,2),A(P(u,5),P(v,5))),...[[t,m1],[r,m2]].map(([s,m])=>mul(V(M(L,m),A(F(1),P(s,5))),trace5(mk(s)))));
const G=V(S(trace5(H),TA),F(5)), f=s=>V(A(s,P(s,4)),A(F(1),P(s,5)));
const delta=mul(L,F(1,4),S(S(f(t),beta),A(M(m1,f(t)),M(m2,f(r)))));
const chk=[gt(S(M(u,v),P(k,2))),...Hsq.map(x=>gt(x)),gt(delta),gt(F(3,100),delta),gt(G,F(3,20)),...c.map(x=>gt(F(5,4),x))];
if(chk.some(x=>!x))throw Error("verification failed");
const show=x=>({exact:x.map(String).join("/"),decimal:Number(x[0])/Number(x[1])});
text({chk,Hsq:Hsq.map(show),c:c.map(show),G:show(G),delta:show(delta),TA:show(TA),TH:show(trace5(H))});

```
