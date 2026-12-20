# Constructing rational six-product approximants on the full zero hypersurface

[The geometric argument](README.md) gives approximants without having
to produce their coefficients. Here is a uniform algorithm. It uses
only the two rational centers in [points.txt](points.txt) and rational
arithmetic, including integer square roots. No oracle for an exact
real root is needed.

**Theorem.** For a rational polynomial of degree exactly 32, divide
by its leading coefficient and center by translation to obtain Y.
Write \(Y=S_0^2+R\) with the polynomial part of the monic square
root as \(S_0\). Assume \(R_{15}=0\). For any integer \(l\ge1\),
[circuit.py](circuit.py) constructs a rational circuit with six
nonscalar products, the same leading coefficient and maximum
coefficient error at most \(2^{-l}\) after undoing the normalization.
If the numerators and denominators of the input have at most B bits
each, every scalar in the circuit has \(O(B+l)\) bits and the
construction takes polynomial bit complexity in \(B+l\).
The constants may be large. For fixed degree, bit size is measured
on the scalar coefficients used by the circuit, not on the unknown
value of the variable. No claim of numerical stability in floating
point arithmetic is intended.

## 1. A bounded problem before undoing the scaling

At precision index n put \(t=2^{-n}, H=t^{-2}\). Write \(I=R_{14}\).
If I is nonzero, take \(b=1\) for positive I and \(b=-40\) for
negative I, and put \(c=I/b\). Otherwise take \(b=1,\ c=t\).
Set
\[
 S=H^{-16}S_0(HX),\qquad e=ct^{36},\qquad
 Z_{15}=1,\quad Z_{14}=b,\quad
 Z_i=R_i t^{2(14-i)}/c\quad (i\le13,\ i\notin E).
\]
Here E denotes the four free slots \(0,1,2,4\); set their Z entries
to zero. The target \(S^2+eZ\) after undoing H differs from Y
outside E only by adding \(ct^2X^{15}\), and, if \(I=0\), also
\(tX^{14}\). We will restore E exactly at the end.

Use the eleven equations of [§2](README.md) with one simplification:
set K to zero **in the residual equations**, computing
\[
                  F=wZ+(T^2\bmod S)
\]
by ordinary monic division. Denote this polynomial system by G.
The error from this simplification will be quadratic in the small
amplitude K of the actual output. At \(t=0\) the two systems are
exactly the ones in [check.py](check.py).

At the appropriate rational center z use the inverse B-matrix
\(B_0=(G'_{\rm lim}(z))^{-1}\) from that check. The implementation
recomputes it by differentiating the Lagrange interpolant on the
integers from \(-6\) to 6 on each axis through z. The limiting
polynomial entries have degree at most ten: T has degree at most two,
the low residual coefficients at most four, the shifted low rows at
most six and the flag differences at most four. Thus the interpolation
is exact. One can also compare the matrix to direct symbolic
differentiation.

Use \(z\) as starting value. Apply \(u\mapsto u-B_0G(u)\),
rounding down to multiples of \(t^{34}\) in every variable after
each update. Stop after \(30n+2\) steps, or when the rounded step
is stationary. Abort this trial if a coordinate moves more than
one from the center. The exact comparisons in [§3](README.md)
make the unrounded map a contraction with derivative norm below
\(1/3\) on a fixed closed box of radius \(10^{-45}\) at the limit,
with center displacement below one third of that radius.
By continuity on this compact box, for all sufficiently small
perturbations the derivative norm is below \(1/2\), and the
displacement below \(2/5\) of that radius. The rounded iterations
therefore stay in the box for large n. Distance to the unrounded
fixed point after the stated steps is \(O(t^{30}+t^{34})\) by
geometric summation, so the residual is \(O(t^{30})\).
Stopping early at a stationary rounded value gives the same bound.
The guard inequalities hold uniformly by compactness and strictness
of the two original checks, including \(w>0\).

## 2. Six products, with no residual assumptions on the emitted circuit

Use the computed T and w. With \(U=[T^2/S]_+\), set
\[
 Q=t^{48}\left\lfloor t^{-48}\sqrt{e/w}\right\rfloor,\qquad
 K=Q^2,\qquad M=S+KU/2.
\]
The floor of the square root is computed by the integer square
root of the floor of its squared argument. For fixed inputs,
\(K=O(e)\) and \(|Kw-e|=O(t^{48}\sqrt e+t^{96})\).
The change from S to M does not affect the flag reconstruction:
\(U\) has degree eight with zero seventh coefficient, and the only
M coefficients needed there are at \(14,13,12,11,10,9,7\).

Use the notation \(p,v,h,k,D_0,E_0,C_0,H_i\) of the eleven
equations. Set
\[
 D_*=X^8+D_0X^6+E_0X^5+C_0X^3,\qquad
 D=D_*+\frac{k}{2pv}(pX^6+vX^5+hX^3).
\]
Since the last three equations are satisfied up to \(O(t^{30})\)
and the denominators stay away from zero,
\(F=F_8D+O(t^{30})\) off E. This is the only place that needs
approximate vanishing of the low equations. In particular
\[
 M^2-KT^2+KF_8D-(S^2+eZ)
  = K(F_8D-F)+(Kw-e)Z+K^2U^2/4 .
\]
Each coefficient outside E is \(O(t^{66})\) for fixed input.
Undoing the scaling costs at most \(H^{29}=t^{-58}\) on these
coefficients, leaving \(O(t^8)\) besides the two initial changes.

For clarity, the gate reconstruction is exact even when G is
nonzero. Put \(\omega=T_8-2pv/k\). Use the twelve-degree flag
\(T_0\) obtained by keeping slots 12,10,9,7 of T, removing its
eighth slot, and setting slots \(6,5,3\) to
\(H_i+\omega(D_*-D)_i\), with the other slots zero.
Then \(T-T_0-T_8D\in E\), and
\[
 V=M-(T_0+\omega D)(X^4+aX^2+b'X)-(\mu-\omega)T_0
\]
has degree at most eight and zero seventh slot.
By the two nonzero guards, [J14 §2](../J14/README.md) constructs
D, \(T_0\) and M after the first two powers in one multiplication
each. The sixth product is \((M-QT)(M+QT)\); add \(KF_8D\)
linearly. The product degrees are \(2,4,8,12,16,32\).
The four E slots can be reset using the first two gates, 1 and X.
The script records every operand in the basis of previous products,
and checks zero remainder on each such expansion.

## 3. Termination and cost

For input bit bound B all normalized coefficients and nonzero
reciprocals in the initial coordinate changes have magnitude at most
\(2^{O(B)}\), by fixed-degree rational arithmetic. The same bound
holds for c and its reciprocal when nonzero I is used. Thus for
\(n\ge C(B+1)\) with C large enough, either \(c\ge 2^{-O(B)}\)
or \(c=t\). Since w stays in a fixed positive compact interval
once the iteration is in its contraction box, \(\sqrt{e/w}>2t^{48}\)
there and the rounded Q is positive. S and Z approach their limiting
values with error at most \(2^{O(B)}t\). Therefore the compact
contraction conditions apply as soon as \(n\ge C_1(B+1)\) for
some absolute constant. The output error after the initial slot
changes, scaling, translation and leading multiplier is at most
\(2^{O(B)}t\). The translation operator on degree 32 has norm
bounded by \(33(1+|\mathrm{shift}|)^{32}\).

Start at \(n=l+1\), check the actual output and double n on failure.
Consequently \(n=O(B+l)\) suffices, including failures at smaller
values. On every trial the stop rule bounds the rounded coordinates,
so every exact arithmetic expression between roundings has bit size
\(O(B+n)\): there are only a fixed number of operations per iteration
and all inverse-matrix entries at the centers are fixed rationals.
The final reconstruction also has fixed size and exact bit lengths
\(O(B+n)\). The sum of iteration counts over the doublings is
\(O(B+l)\). This proves the stated bit bound and termination.
On compact sets of real targets of exact degree 32 in this hypersurface,
one can first approximate the leading multiplier, shift, S and the
allowed R slots by rationals with \(O(l+1)\) bits, keeping \(R_{15}=0\).
The reconstruction of the target from these data is polynomial, hence
Lipschitz on a compact neighborhood. This gives the same linear bit
bound for existence of rational circuits on the compact set.

## 4. Replay

Use Python 3.12 and python-flint 0.9.0. The independent verifier uses
only Python's standard library. Input lists coefficients in ascending
order, using integers or strings such as `"-3/7"`.

~~~sh
python -B circuit.py
python -B circuit.py --input example.json --bits 40 --output six.json
python -IB replay.py example.json six.json 40
~~~

The example has leading coefficient \(-3\) and center shift 1.
It was formed from \(S_0=X^{16}+X^{13}-X^9+3X^2+1\) and
\(R=5X^{14}-3X^{13}+7X^{11}+3X^3+1\) by shifting X to \(X+1\)
and multiplying by \(-3\). The independent replay multiplies rational
coefficient lists, with no access to the inverse solver.
The proof covers the full zero hypersurface and does not settle
the general degree-32 question.
