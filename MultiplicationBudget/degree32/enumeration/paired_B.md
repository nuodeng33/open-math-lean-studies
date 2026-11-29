# Paired signed tropical test for chart B

The tested instance uses the $20\times12$ centered chart and the same 24 nonzero native coordinates $p_1,\ldots,p_{24}$ in both triangular presentations. The centered coordinate $p_0$ is fixed at zero. Pivot choices 0 and −1 from the support enumerator give twelve residuals and twelve pivot identities each, imposed on that shared valuation and sign tuple. Every target $t_j$, $2\le j\le29$, has positive leading coefficient and valuation $32^{30}q_j+32^j$, with $q_{29}=-1$ and all other $q_j=0$. Only this profile and sign choice was run.

For the last-pivot presentation the ordered free coordinates are $(1,2,4,5,6,9,10,11,12,15,19,20)$. Write $z=p_{10}$. Exact expansion over the rational polynomial ring in the source and target coordinates gives row 14 as $\ell z+c$ and row 22 as $az^2+bz+d$. Their common real zeros satisfy $R=ac^2-bc\ell+d\ell^2=0$ and $D=b^2-4ad\ge0$, including where $\ell$ or $a$ vanishes. In the filter, equality requires minimizing terms of both signs. The weak inequality requires at least one positive minimizing term and permits tied cancellation to zero. This is a necessary test on nonzero real Puiseux coordinates.

The three summands of $R$ have a combined 6,779 source exponents. Collecting across summands before projecting out the target exponents leaves 6,692 source exponents and 44,293 full monomials. The direction $(1,1,1,1,1,1,1,-1,1,1,-2,1)$ exposes the unique formal minimum $p_{11}p_{19}$ of weight $-3$. Its three target-dependent coefficients are $0,-t_2^5/16+t_2^3t_4/2-t_2t_4^2$, and the additive inverse of the second coefficient. Their nonzero leading coefficients have signs $-,+$ at valuation 5,120. The corresponding terms cancel identically, leaving minimum $-2$. The expanded $D$ has 8,255 full monomials and 1,928 surviving source exponents. Its single lost formal source exponent is a midpoint of two surviving exponents.

The SMT file contains 24 real input valuations, 24 Boolean input signs, 50 row minima and 54,158 projected terms. It is 13,209,788 ASCII bytes with LF endings, SHA-256 `1932f045cd25f24379157d170f847f01dd01f81feead0504fb81199dd2648643`. Generate it and verify the cancellation using Python 3.12 and python-flint 0.9.0 in this directory.

~~~sh
python row14_22.py
python paired_filter.py B-pair-1.smt2 --profile 1 --signs 0
~~~

Z3 4.13.3 was invoked once with `-T:50 -memory:450`, under a 512 MiB Windows per-process limit and an outer 55-second wall timer. It returned `(error "out of memory")` after 4.01 seconds, exit 101. The solver produced neither a decision nor a valuation/sign witness. This run gives no exclusion or feasibility conclusion for chart B.

## A universal witness for the strengthened filter

An independent fixed-direction check gives a witness for every finite target valuation profile and every choice of target signs. Give $p_i$ negative sign exactly when $i$ is odd, and valuation $-M w_i$, where $w_i$ is its source weight. The checker expands all 50 polynomials and verifies term by term that each polynomial has a common weighted degree $h$ when $t_j$ has weight $j$. In every row there are terms with no target factor. For any finite target valuations $\lambda_j$, take an integer $M>\max(0,\max_j(-\lambda_j/j))$. A monomial with target exponent $\beta$ has valuation

$$
-Mh+\sum_j\beta_j(\lambda_j+Mj).
$$

Consequently exactly the target-free terms attain the minimum. Their rational coefficients already include all cancellations. Integer sign parity in the 24 source coordinates gives positive and negative terms on each of the 49 equality faces. The $R$ face contains 684 positive and 684 negative terms. The $D$ face contains 213 positive and 190 negative terms, meeting the necessary weak-inequality condition. Reproduce all 50 signed counts with `python homogeneous_escape.py` and python-flint 0.9.0. This witness prevents the strengthened filter from rejecting any such target profile. A lift from these signed face conditions to real chart points remains a separate question.
