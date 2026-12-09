# 159. Close cell 11, q diverging more slowly than b

Put h=1/q,u=q/b,k=bJ,R=r-2/3; all have positive
order in this cell when nonzero. The exact undominated
supports are in 157's r23 valuation scout. Put λ=v(k).
The H18 terms have possible lowest orders from R²,Rk,k²,hu.
If hu is strictly below 2 min(v(R),λ), H18 is impossible.
After scaling H18 and H15 as in the receipt, their hu
terms cancel in the residue at 2 min(v(R),λ). The
combined initial expression is proportional to
9R²-72Rk+80k². If v(R)≠λ one term is unique; hence
v(R)=λ and R/k has residue 20/3 or 4/3.

At residue 20/3 both H18/H15 leading normal forms vanish,
forcing v(hu)>2λ. The combination of R³,R²k,Rk² in H19
vanishes at that residue. If v(u)≤2λ, the u(R−4k/3)
terms have nonzero leading coefficient of order v(u)+λ,
and the other hu² term is strictly higher. Therefore
v(u)>2λ. Set u=k² z, z positive. Normalize after R=kA.
At this high branch W,P/k,Q/k,s0/k all have unit
centers (after original h,u monomial normalization).
The original h,u powers cancel in W*P*Q/s0² and so does
k². Thus tau is a unit, not a pole.

At residue 4/3, H18 gives hu/k² of residue -864/25.
Write z=k²/u, B=hu/k²; z positive since h is positive.
Substitute R=kA,h=zB. After the recorded monomial
normalizations all polys are regular in A,B,k,u,z
with toric relation uz=k². The high H19,H18 (A,B)
determinant is a unit. S=s0 and T=guard after dividing
their recorded normalizations have proportional center
first jets; cancel them by those constant multipliers
and divide by k to give E exactly in the toric ring
(checked by normal monomials). The (A,B) Jacobian
of S,E is a unit. Its formal graph has S=T=0, and the
normalized q slope is nonzero there: before the extra
k division the exact identity is S=A_slope+h²u C,
with C a unit at the center (same C as 156 after the
coordinate change). In the extra normalized chart this
is S=A_slope+k z B² C, so at S=0 the slope is nonzero.
The completed toric coefficient ring here is a domain,
as witnessed by k=st,u=s²,z=t² with unique monomial
normal forms. This is a proof of a ring identity, not
an auxiliary residue-degree count. Exact cleared guard
identities give H19,H18 on the formal graph; their
unit determinant gives uniqueness. Evaluating on an
actual branch contradicts s0 nonzero.

Only original other-pair cone 12 remains. This still
does not prove the generic global B-fiber parity.
