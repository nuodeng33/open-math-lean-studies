# 上界：强化中段松弛的严格可行点

### Explicit middle-window relaxed example
Define U with columns (1,1)/sqrt(2) and (−1,1)/sqrt(2); H=U diag(1,t) Uᵀ at t=1/2. Let V=U diag(1,t²) O with O=(1,z;−z,1)/sqrt(1+z²), z=41/100. V is positive, det V=t², and (VVᵀ)₁₂=W=15/32; diagonals equal 17/32. Put β=9/100, α=8/25 and L=1+t⁵. Take A as the direct sum of x_i U diag(1,r_i) Uᵀ over (r_i,λ_i)=(t,(1−β)(1−α)),(1/100,(1−β)α), with x_i⁵=Lλ_i/(1+r_i⁵), plus two equal scalar blocks y with y⁵=Lβ/2. P on each pair selects the first coordinate; P on the two scalar blocks selects exactly one of the two. Reordering puts this into a real, positive definite, two-row-block A, each row of dimension 3. These are internal blocks, not compression-table columns or rays. Then tr A⁵=L, tr PA⁵=L/2, and the diagonal spectral defect of the preceding notes is Lβ/4 (the pair eigenvectors each have P expectation 1/2; the scalar eigenspace has eigenvalues 0,1 for P). This description also works if eigenvalues collide by orthogonal direct-sum additivity.

The only positive masses of μ are Lλ_i/[4(1+r_i⁵)]. Put f_j(s)=(s^j+s^(5−j))/(1+s⁵) and q(s)=s⁴/[(1+s+s²+s³)(1+s⁵)]. The gaps Δ_j=L/4·[f_j(t)−β−Σ λ_i f_j(r_i)] and normalized fourth-budget slack 8q(t)−β−8Σ λ_i q(r_i) follow from the exact identities in the 15:53 UTC note. Both gaps and that slack are positive, individually certified below. For a_j,b_j the two entries of V in column j, assign d_j=a_jb_j e_j, with e₂=2e₁ and e₁=Δ₁/(a₁b₁+2a₂b₂). These satisfy the contact sum and give the positive contact matrices J_j in U69 (1) with the listed entrywise Hölder tests and γ=10001/10000. Schur formulas are those in U69 §4 and the preceding note; Ξ=0 by row swap, U_Σ=2[Σ λ_i u(r_i)−u(t)] for u(s)= L/(1+s⁵)·((1+s)/2)·((1−s)/2)^4. Scalars have zero cross-block and do not contribute to U_Σ. Pair and scalar fifth-trace formulas for the A diagonal and cross blocks are in the checker.

For this example only, the 5/4 power of the norm of PA⁴(I−P) equals Σ [Lλ_i/(1+r_i⁵)]·[(1−r_i⁴)/2]^(5/4). The corresponding quantity for each diagonal block of A⁴ is Lβ/2 + Σ [Lλ_i/(1+r_i⁵)]·[(1+r_i⁴)/2]^(5/4). All estimates on 5/4 powers in the checker use rational bracketing to 10^−8, with the comparisons made by exact fourth powers. The diagonal budget is also universally necessary for real T by triangle: γ‖P A⁴P‖₅⸍₄≤Σ a_j² and analogously for the other row, since each summand is T_{1j}T_{1j}*. Strict feasibility persists locally in t by continuity of the explicit formulas at fixed β, α, r₂, γ, z and e₂/e₁. No width is claimed. A real T lifting these data, and the full finite inequality U69 (2), are not asserted. Actual candidate windows need further necessary conditions.

## 精确复核代码

```js

const F=(a,b=1)=>{a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b}let x=a<0n?-a:a,y=b;while(y){[x,y]=[y,x%y]}return [a/x,b/x]};
const A=(p,q)=>F(p[0]*q[1]+q[0]*p[1],p[1]*q[1]),N=p=>[-p[0],p[1]],S=(p,q)=>A(p,N(q)),M=(p,q)=>F(p[0]*q[0],p[1]*q[1]),V=(p,q)=>M(p,F(q[1],q[0])),P=(p,n)=>F(p[0]**BigInt(n),p[1]**BigInt(n)),add=(...x)=>x.reduce(A,F(0)),mul=(...x)=>x.reduce(M,F(1)),gt=(x,y)=>S(x,y)[0]>0n;
const t=F(1,2),r=F(1,100),b=F(9,100),alpha=F(8,25),z=F(41,100),eta=F(2),G=F(10001,10000), one=F(1),two=F(2),h=F(3,4),g=F(1,4),v=P(t,2),L=A(one,P(t,5)),W=F(15,32),Rcap=F(17,32),mod=A(one,P(z,2)),base=M(two,mod);
const pairs=[[t,mul(S(one,b),S(one,alpha))],[r,mul(S(one,b),alpha)]];
const ag=fn=>add(...pairs.map(([s,m])=>M(m,fn(s)))), l=s=>V(L,A(one,P(s,5))), f=(s,j)=>V(A(P(s,j),P(s,5-j)),A(one,P(s,5)));
const q=s=>V(P(s,4),mul(add(one,s,P(s,2),P(s,3)),A(one,P(s,5))));
const d=mul(L,F(1,4),S(S(f(t,1),b),ag(x=>f(x,1)))), dd=mul(L,F(1,4),S(S(f(t,2),b),ag(x=>f(x,2))));
const four=S(mul(F(8),q(t)),A(b,mul(F(8),ag(q))));
const [a1,b1,a2,b2]=[A(one,M(v,z)),S(one,M(v,z)),S(z,v),A(z,v)];
const w=[V(M(a1,b1),base),V(M(a2,b2),base)], e1=V(d,A(w[0],M(eta,w[1]))), e=[e1,M(eta,e1)], ds=e.map((x,i)=>M(x,w[i])),Q=add(...w.map((x,i)=>V(x,e[i]))),chi=V(A(M(a1,b2),M(a2,b1)),M(v,base));
const cx=F(3),cx2=F(6), cy=F(-45,8);
const X=[V(A(cx,M(P(z,2),cx2)),mod),V(A(cx2,M(P(z,2),cx)),mod),V(M(z,S(cx,cx2)),mod)],Y=[V(mul(F(-2),z,cy),mod),V(mul(two,z,cy),mod),V(M(S(one,P(z,2)),cy),mod)];
const px=A(M(v,X[2]),M(chi,W)),py=add(M(v,Y[2]),w[1],N(w[0]));
const u=s=>mul(l(s),V(A(one,s),two),P(V(S(one,s),two),4)),Us=M(two,S(ag(u),u(t)));
const s11=add(M(F(4),Us),N(M(A(F(7),P(chi,2)),d)),M(two,A(M(ds[0],X[0]),M(ds[1],X[1]))),V(P(px,2),Q));
const s12=add(N(M(chi,S(ds[1],ds[0]))),M(ds[0],Y[0]),M(ds[1],Y[1]),V(M(px,py),Q));
const s22=S(V(P(py,2),Q),M(F(4),A(d,dd))),det=S(M(s11,s22),P(s12,2));
const mass=mul(L,b,F(1,2)),B5=A(mass,ag(s=>mul(l(s),P(V(A(one,s),two),5)))),Z5=ag(s=>mul(l(s),P(V(S(one,s),two),5)));
const dia=[a1,b1,a2,b2].map((x,i)=>S(h,V(M(ds[i>>1],base),P(x,2)))),off=e.map(x=>A(g,x)),D=off.map((x,i)=>S(M(dia[2*i],dia[2*i+1]),P(x,2)));
const brackets=x=>{let a=0n,b=200000000n,n=100000000n;const x5=P(x,5);
  if(!gt(P(F(b,n),4),x5))throw Error("out of bracket");
  while(b-a>1n){let m=(a+b)/2n;if(gt(P(F(m,n),4),x5))b=m;else a=m}return [F(a,n),F(b,n)];};
const cU=ag(s=>M(l(s),brackets(V(S(one,P(s,4)),two))[1]));
const rowU=A(mass,ag(s=>M(l(s),brackets(V(A(one,P(s,4)),two))[1])));
const chk=[gt(d,F(29,1000)),gt(dd,F(12,1000)),gt(four,F(8,1000)),gt(s11,F(40,1000)),gt(s22,F(77,1000)),gt(det,F(24,10000)),...dia.map(x=>gt(x,F(0))&&gt(B5,P(M(G,x),5))),...D.map(x=>gt(x,F(0))),...off.map(x=>gt(Z5,P(M(G,x),5))),gt(brackets(V(W,G))[0],cU),gt(brackets(V(Rcap,G))[0],rowU)];
const n=([a,b])=>Number(a)/Number(b); text({chk, approx:[d,dd,four,s11,s12,s22,det,cU,rowU,brackets(V(W,G))[0],brackets(V(Rcap,G))[0]].map(n),powers:[...pairs.flatMap(([s])=>[brackets(V(S(one,P(s,4)),two)),brackets(V(A(one,P(s,4)),two))]),brackets(V(W,G)),brackets(V(Rcap,G))].map(x=>x.map(n))});
```

