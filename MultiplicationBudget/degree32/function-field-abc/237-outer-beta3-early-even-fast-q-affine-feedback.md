# 237. Affine feedback removes the medium-q lower cutoff

Keep corrected 207's active early-even p0/r-unit, later-odd,
unit-J0 chart. Put γ=−v(q)>0 and δ=v(t/q³)>0.
No such place exists if
`δ<γ,   3e+2δ<2`.
This replaces γ≥2e+2δ in 236 by the weaker γ>δ.
Nonvanishing of frozen Δ is not needed.

As in 236, H18 and e+δ<2 give f=v(d2)=e+δ, since
the lower q coefficients gain at least γ>δ. Let
M=v(m)>3, N=3+2e and use the same H17 feedback as 236
(the H17 bound needs only δ<γ):
`v(T17)≥min(M,N+γ)−δ`.
On 207's profile v(T18)=e.

Use the exact identity of 224
`(q+c9)D=c7 T17+B*+p²S/2`,
where D=B0/q=−B1, c7=−2T18/3, and B*=B−p²S/2.
Eliminate S using S=(Ξ0+D)/(q−2p). The coefficient of
D after substitution has order −γ. Crucially B* has no
d6, d7, d9 or other nonquartic slots of order only e: its
variables are m,d2,p and the frozen Y's. Therefore use
the actual f, not e, in its weight bounds. The replay
checks its constant block has order ≥C=min(5,3+3f),
its m-linear coefficient ≥f, and higher coefficients
are integral. Since M>3>f, v(B*)≥min(C,M+f).
Also v(Ξ0)=K=3+3f by 211. These exact identities yield
`v(D)≥min(e+M−δ,e+N+γ−δ,C,M+f,K+γ)+γ`.

Now use the affine equation again and S=λm+Δ with
v(λ)=f. Subtracting f gives
`M ≥ min(5−f,3+2f+γ,M+2γ−2δ,N+3γ−2δ,C+2γ−f)`.
The self-higher term can be discarded since γ>δ.
Every remaining entry is strictly above 3+2e+δ:
for the first use 3e+2δ<2, for the N term use γ>δ,
and the last is either 5−f+2γ or 3+2f+2γ.
Thus T17 has order >3+2e by the H17 bound.
The displayed bound on D then gives v(B1)>3+3e
because f>e, e<2/3, and γ>δ. Consequently all
the remaining K7,K9 comparisons of 236 apply.

We have m,K7 above order 3+2e and K9 above 3+3e.
The original low R5 calculation of 232 determines
J/(Y3 d6²) at residue, and low R11 again leaves the
nonzero leading cubic −Y3 d6³. This proves the
nonexistence in the stated cone.

The 237 replay checks the B* dependencies, actual-weight
bounds, and scalar comparisons. The resonance δ≥γ,
the range 3e+2δ≥2, and global parity remain open.
