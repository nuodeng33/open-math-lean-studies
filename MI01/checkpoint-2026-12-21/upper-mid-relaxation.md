# 上界：中段松弛与真实交叉块约束

### Exact relaxed family, full interval
Use U=[(1,1)^T,(-1,1)^T]/√2, H=U diag(1,t)U^T, W=(H^4)_12=(1-t^4)/2, L=1+t^5. Use three internal spectral blocks, not three columns or rays. Set α=t/4 and take (r_i,λ_i)=(t,1−α),(t/20,α/2),(t/10,α/2). On each two-dimensional pair take A_i=x_i U diag(1,r_i)U^T with x_i^5=λ_i L/(1+r_i^5); A is their direct sum. Let P be the direct sum of the first-coordinate projections, reordered if desired as a rank-three first row. A is positive definite, tr A^5=L, tr P A^5=L/2 and D=0: the diagonal of P is 1/2 in each spectral pair and every cross-pair entry of P is zero, so a shared eigenvalue across pairs causes no issue. Each atom in μ has mass x_i^5/4. The common-measure identity is exact because ∫(1+r^5)dμ=L/4.

Write f_j(r)=(r^j+r^{5−j})/(1+r^5). The difference Δ_j equals αL/4·[f_j(t)−(f_j(t/20)+f_j(t/10))/2]. For 0<t≤3/5 and r≤t/10, f_1(t)≥t, f_1(r)≤r+r^4<(11/100)t. Also f_2(r)<t²≤f_2(t), f_2(t)≤(8/5)t², so 0<Δ_2/Δ_1<2t, with δ=Δ_1>0. For the fourth budget, the per-unit common-mass integrand is h(r)=r⁴/((1+r+r²+r³)(1+r⁵)). Its logarithmic derivative multiplied by r is positive on (0,1): the first subtracted term is a weighted mean of 0,1,2,3 with decreasing weights and hence ≤3/2; the second is 5r⁵/(1+r⁵)<5/2. Thus the budget is strict.

Use O=(1,z;−z,1)/√(1+z²) and z=5t²/4. The four entries of V=U diag(1,t²)O, multiplied by √(2(1+z²)), are 1+t²z, z−t² in row one, and 1−t²z, z+t² in row two. They are positive and det V=t². Neither column is zero; at t=1/2, the shorter/longer column norm ratio is about 0.399, and both row lengths agree. By the spectral-basis derivative in the preceding checkpoint or U07, G=|g_mis|/W=(1+t+t²+t³+t⁴)(1−z²)/[(1−t⁴)(1+z²)]. To see G>1+t, put S=1+t+t²+t³+t⁴. The numerator after subtracting 1+t over this denominator is t²+t³+(2+t)t⁴−(25/16)t⁴[S+(1+t)(1−t⁴)]. The bracket equals 2+2t+t²+t³−t⁵≤3.776 for t≤3/5 and multiplied by 25/16 is <6. Thus the numerator exceeds t²(1+t−4t²)>0, since 4t²≤(12/5)t. With d_j=δ a_jb_j/W, Q_*=W²/δ and g_mis²/Q_*=G²δ>(1+2t)δ>δ+Δ₂. This is the actual optimized two-column mismatch, not just its corollary G>1. The result concerns exactly the constraints assigned, not every necessary condition on an actual extremum.

### Exact U69 midpoint and complementary real-block check
Take t=1/2, z=149/400 and e₂/e₁=27/10, where w_j=a_jb_j, e₁=δ/(w₁+(27/10)w₂), d_j=w_j e_j. For the Schur entries in U69 §4, the row swap symmetry yields Ξ=0. U_Σ=α[u(t/20)+u(t/10)−2u(t)], u(r)=L/(1+r⁵)·(1+r)/2·((1−r)/2)^4. In the U basis prior to rotation and after whitening, C_x=diag(3,6), C_y has zero diagonal and both off-diagonal entries −45/8. Conjugate both by O; compute χ=(a₁ b₂+a₂ b₁)/t², ψ_x=t²(C_x)₁₂+χ W, ψ_y=t²(C_y)₁₂+w₂−w₁, with ψ_y=2g_mis signed. Exact arithmetic proved s₁₁>13/1000, s₂₂>37/1000, determinant>35/100000. The symbolic contact matrices J_j=H−d_j(1/a_j,−1/b_j)(1/a_j,−1/b_j)^T each have positive diagonal and determinant (approx 0.437 and 0.125); their diagonal entries to the fifth power are strictly below tr B^5=tr D^5 and their off-diagonal entries to the fifth power strictly below tr |Z|^5. Since all comparisons are strict, these relaxed tests are also feasible on some neighborhood of t=1/2. We do not assert a uniform window for those added checks or any lift to actual contacts.

The real missing constraint is γ‖P A^4(I−P)‖_{5/4}≤∑_j ‖T_{1j}‖_{5/2}‖T_{2j}‖_{5/2}=W. It needs no division by γ to exclude the family: γ>1 and the pair construction gives the off-diagonal Schatten norm raised to 5/4 as L/2^{5/4} ∑λ_i [(1−r_i⁴)^{5/4}/(1+r_i⁵)], strictly greater than W^{5/4} because two r_i<t with positive weights. This check is distinct from the elementwise Hölder tests with A rather than A^4. It is a useful condition to test even if the main line already knows the triangle/Hölder argument. It is not a proof of a finite window exclusion. A future route can try to link this norm to the spectral-coupling measure without asserting an equality valid only for simultaneous spectral pairs.

## 精确复核代码

```js

const F=(a,b=1)=>{a=BigInt(a);b=BigInt(b); if(b<0){a=-a;b=-b}let x=a<0?-a:a,y=b;while(y){[x,y]=[y,x%y]}return [a/x,b/x]};
const A=(p,q)=>F(p[0]*q[1]+q[0]*p[1],p[1]*q[1]), N=(p)=>[-p[0],p[1]], S=(p,q)=>A(p,N(q)), M=(p,q)=>F(p[0]*q[0],p[1]*q[1]), I=p=>F(p[1],p[0]), V=(p,q)=>M(p,I(q)), P=(p,n)=>F(p[0]**BigInt(n),p[1]**BigInt(n)), sum=(...x)=>x.reduce(A,F(0)), mul=(...x)=>x.reduce(M,F(1)), gt=(p,q)=>S(p,q)[0]>0n;
const t=F(1,2), z=F(149,400), eps=F(1,8), eta=F(27,10), r=[F(1,40),F(1,20)], one=F(1),two=F(2), h=F(3,4), g=F(1,4), L=A(one,P(t,5)), mod=A(one,P(z,2)), base=M(two,mod), tv=P(t,2);
const [a1,b1,a2,b2]=[A(one,M(tv,z)),S(one,M(tv,z)),S(z,tv),A(z,tv)];
const ws=[V(M(a1,b1),base),V(M(a2,b2),base)],W=A(...ws);
const makef=(s,j)=>V(A(P(s,j),P(s,5-j)),A(one,P(s,5))); const gap=j=>mul(eps,L,F(1,4),S(makef(t,j),mul(F(1,2),A(...r.map(x=>makef(x,j))))));
const d=gap(1),dd=gap(2),e1=V(d,A(ws[0],M(eta,ws[1]))),e2=M(eta,e1), ds=[M(ws[0],e1),M(ws[1],e2)],Q=A(...ws.map((v,i)=>V(P(v,2),ds[i]))),chi=V(A(M(a1,b2),M(a2,b1)),M(tv,base));
const c=F(3),cc=F(6),cyoff=F(-45,8); // -(3/4)*(1+1/2+1/4+1/8)/(1/4)
const Cx=[V(A(c,mul(P(z,2),cc)),mod),V(A(cc,mul(P(z,2),c)),mod),V(M(z,S(c,cc)),mod)],Cy=[V(mul(F(-2),z,cyoff),mod),V(mul(F(2),z,cyoff),mod),V(M(S(one,P(z,2)),cyoff),mod)];
const psix=A(M(tv,Cx[2]),M(chi,W)),psiy=sum(M(tv,Cy[2]),ws[1],N(ws[0]));
const u=(s)=>mul(V(L,A(one,P(s,5))),V(A(one,s),two),P(V(S(one,s),two),4));
const Us=M(eps,S(A(...r.map(u)),M(two,u(t))));
const s11=sum(M(F(4),Us),N(M(A(F(7),P(chi,2)),d)),M(two,A(M(ds[0],Cx[0]),M(ds[1],Cx[1]))),V(P(psix,2),Q));
const s12=sum(N(M(chi,S(ds[1],ds[0]))),M(ds[0],Cy[0]),M(ds[1],Cy[1]),V(M(psix,psiy),Q));
const s22=M(F(4),S(V(P(V(psiy,two),2),Q),A(d,dd))),det=S(M(s11,s22),P(s12,2));
const block=(a)=>sum(M(S(one,eps),P(V(a?A(one,t):S(one,t),two),5)),mul(eps,L,F(1,2),A(...r.map(s=>V(P(V(a?A(one,s):S(one,s),two),5),A(one,P(s,5)))))));
const B5=block(true),Z5=block(false), contact=[a1,b1,a2,b2].map((a,j)=>S(h,V(ds[j>>1],V(P(a,2),base)))), off=[A(g,e1),A(g,e2)];
const contactDet=off.map((o,i)=>S(M(contact[2*i],contact[2*i+1]),P(o,2)));
text({checks:[gt(s11,F(13,1000)),gt(s22,F(37,1000)),gt(det,F(35,100000)),...contact.map(a=>gt(a,F(0))&&gt(B5,P(a,5))),...contactDet.map(a=>gt(a,F(0))),...off.map(a=>gt(Z5,P(a,5)))],approx:[d,dd,s11,s12,s22,det,...contactDet].map(([a,b])=>Number(a)/Number(b))});

```

