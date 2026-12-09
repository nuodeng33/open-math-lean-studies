# 244. The intervening positive-q faster-t rates are even

Keep the corrected 206 active early-even p0/r-unit support
with later odd inputs and unit J0, over the rational generic
frozen base. All places with t a pole and q,p of positive
order are even. Sections 228 and 243 give the low-e and
delayed parts. Here we prove the remaining whole region
`2/3<e<2, 0<μ=min(v(q),v(p))<2e`.
Combining with 234 and 228 settles the specified faster-t
support at all q rates. This does not settle the global
boundary or B parity.

Let τ=v(t)<0, K=3+3e, N=min(5,3+2e), M=v(m)>3.
Since μ<2e<e+2, loss of the first term of F is already
even by 226. Assume v(F)=2μ. Set
`L=min(5−e,3+2e−μ)`; then 3<L<N and μ+L≤3+2e.
The proof uses the whole quadrilateral with vertices
(2/3,0), (2/3,4/3), (2,4), (2,0); its interior includes
every pair under consideration.

As in 228 the fixed H18 and T18−3d6 have order ≥e+μ,
so v(T18)≥e+μ−τ and v(d6)≥e+μ. With that improved d6
weight the exact fixed H17 has constant term of order
≥3+2e in m,J,K7 (q powers counted). The coefficient of
degree j≥1 has order ≥μ−3(j−1). Use the low R5 and
T17 baseline bounds from 225,223:
`v(J),v(K7)≥min(M,v(T17),N)>3`.
Since μ+L≤3+2e, the fixed H17 and the equation give
v(T17)+τ≥μ+min(M,v(T17),L). Dropping the self-higher
alternative gives v(T17)≥μ+min(M,L)−τ.

The exact B* has constant term of order >K+μ and each
coefficient of m^j for j≥1 has order >e+2μ−3(j−1).
The replay uses affine monomial inequalities at all
four vertices, with at least one strict vertex for
each strict monomial. Inside this open polygon the
strict inequalities follow. In particular
v(B*)>min(K+μ,M+e+2μ), as M>3.

If M<L then S has exact order M+e by S=λm+Δ,
v(λ)=e and v(Δ)≥5. But all terms in
`F S=(q+c9)Ξ0+c7 T17+B*`
lie above 2μ+M+e: the first has order ≥K+μ
and M<3+2e−μ, the mixed term has order at least
M+e+2μ−2τ, and the last is above by its bounds.
This contradiction gives M≥L, v(T17)≥μ+L−τ,
and v(J),v(K7)≥L.

## Below the transition μ<3e−2

Here L=5−e. In the affine equation the first term
has order ≥K+μ>5+2μ, the mixed term has order
≥5+2μ−2τ, and B* has order >5+2μ. Thus S has order
>5. The generic nonzero order-five Δ then gives
M=5−e. Moreover D=(q−2p)S−Ξ0, so B1=−D has
order >5. Finally T17 has order >M. These are
the exact hypotheses required by the original low
R11 computation of 234, whose nonzero order-five
residue (8/45)r²Δ_0 excludes the place.

## Above or at the transition μ≥3e−2

Here L=3+2e−μ. Now the mixed product and B* have
order >K+μ, yielding v(S)≥K−μ and
`(q−p)S ≡ (q−p)² Ξ0/F modulo order >K`
since q+c9≡q−p modulo order >μ. Consequently
v(B1)≥K by the second affine identity.

The constant-in-t R has order ≥K. In fact q³ has
coefficient (64Δ−44S)/5; its contribution is at
least K since K−μ≤5. In the q² and q terms use
the 223 removals and bounds as in 228: the linear
m and T17 coefficients have order ≥e, J has order
≥L, and count each q power in the m-free bound below.
The remaining q⁰ terms require the sharper checks:
the positive-degree m coefficients have order
≥e+μ−3(j−1) in degree j, and the T17 coefficient
has order ≥e+μ after the d6 lift. The B1 multipliers
are integral. For q² and q the degree-at-least-two
m coefficients are integral by 223, so 2M>L+e
suffices before the q gain. For the m-free remainders
of q², q and q⁰, check the order including each
q power directly on the upper triangle with vertices
(2/3,0), (2/3,4/3), (2,4). The coarse min(5,K)
bound from 223 alone would not suffice here.
The replay verifies all these stronger bounds.

The t slope initial at order K is therefore the
expression of 227:
`(5/2)d2³Y3 * (F−3(q−p)²)/F`.
It must vanish, since τ<0 and the fixed part is
at least K. The residue equation is again
`(4 res(q/p)−3)²=−3`, forcing an even degree.
No strict inequality on μ−(3e−2) is used here;
the boundary with frozen Δ follows from the same
affine congruence. The certificate checks the
polynomial coefficients and inherits the exact
low R11 and original-residue quadratic checks.
