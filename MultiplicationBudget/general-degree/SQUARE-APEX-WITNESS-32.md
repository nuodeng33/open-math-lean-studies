# Two regular A inverses at the critical common example

Use the last example in [SQUARE-APEX-32](SQUARE-APEX-32.md).
At zero pure shift $A=B=D=0$, $b=0$, set the cubic-layer labels
$$
        (c,w,x,y,z)=
  (843/1156,\ 15/289,\ 15/2312,\ 15/4624,\ 3/4624).
$$
The two simplified B and C systems miss, and chart A has a strict
fold at the zero endpoint in that note. Nevertheless there are
**at least two regular A choices** on other parts of the solution
set. Both remain available near this tuple, including perturbations
of the three pure center parameters and all six direction labels.
This exemplifies a distinction between a fold on a selected local
graph and failure of a direction in the original six-product problem.

Use the original seven rows (5) of [NEGATIVE-A-32](NEGATIVE-A-32.md)
in the order displayed there. Write $V$ for the gate parameter A.
The [check](square_apex_witness32.py) starts directly from the
polynomials of (4) there with zero second layer. It uses the
scaled labels $(0,ct^2,wt^3,xt^4,yt^5,zt^6)$. In variables
$(j,g,f,W,d,V,t)$ the two roots obey respectively
$$
             |j-0.19556|<10^{-4},\qquad
             |j-0.42833|<10^{-4}.
$$
The choices are counted as parameter values in this chart.
No equivalence-class count is asserted.

For each initial integer tuple divided by $10^5$, six Newton steps
rounded to ball midpoints propose a center $v$. Call the seven
rows $F$ and let $B_0$ be the midpoint of a ball inverse of $DF(v)$.
The proof uses 260-bit ball enclosures and the real box of maximum
radius $r=2^{-80}$ about $v$. It checks
$$
  \|B_0F(v)\|_\infty<r/4,\qquad
  \|I-B_0DF\|_\infty<1/4
$$
on that box for the derivative bound. Thus the fixed-matrix
Newton map sends the box strictly into itself and is a contraction.
Both square matrices in the product are invertible. Each box
contains a simple real root with $t,j>0$. The script verifies that
the absolute values of $V,W,n$ and the two guards in (6) of
NEGATIVE-A-32 exceed $10^{-6}$ throughout. Hence both roots give
physical lifts by the implicit function theorem there. Their
distinct j intervals persist on a smaller common neighborhood.

Run `python -B square_apex_witness32.py` beside
[negative_a32.py](negative_a32.py) with Python 3.12, SymPy 1.14
and python-flint 0.9. See [the replay](square-apex-witness32-replay.txt).
