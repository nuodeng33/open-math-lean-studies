# The algebraic boundary at ten products

In the real same-degree model of [MF-25](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-functions-and-stability/MF-25/README.md),
$$
                        d_{\rm alg}(10)=88 .
$$
Here $d_{\rm alg}$ measures absence of a nonzero rational coefficient relation, equivalently existence of a nonempty real open image. [ODD-FRONTIER](ODD-FRONTIER.md) excludes degree 89 and every larger degree directly. [KHAN-SIEVE](KHAN-SIEVE.md) gives another proof from degree 90 onward. The following ten-product chart proves the matching lower bound. The argument does not decide Euclidean density in degree 88.

## 1. The chart

Use a fresh list of independent coefficients for every bracketed linear combination. Concatenation appends entries to an ordered list. First compute $X^2$, then
$$
 Q=X^2(X^2+tX),\qquad R=X^6+aX^5+cX^3 .
$$
Indeed, with $w=a-t,\ v=c+t^2w$, the third product gives
$$
              R=(Q+vX)(X^2+wX)-twQ-vwX^2 .
$$
Put $L=(X,X^2,Q)$, $F=(L,R)$ and form
$$
 \begin{aligned}
 S&=(R+[L])(X^2+[(X)]),\\
 H&=(S+[F])(R+[L]),\\
 B&=(H+[(F,S)])(S+[F]),\\
 C&=(H+[(F,S)])(S+[F])-B .
 \end{aligned}
$$
Now $S,H,B$ are monic of degrees $8,14,22$ and $C$ has degree at most 20 by the common term $HS$.

With $J=(F,S,H,C)$ form
$$
 D=(B+[J])(B+[J]),\qquad
 E=(B+[J])(B+[J])-D .
$$
Here $D$ is monic of degree 44, and the common $B^2$ cancels so that $E$ has degree at most 42. Finally set $U=(J,B,E)$, compute
$$
 G=(D+[U])(D+[U])
$$
and use the output $[(1,U,D,G)]$. Thus $G$ is monic of degree 88 throughout the family. At the repeated degrees the differences $C$ and $E$ are included with independent weights in the next two factors. This permits variation in both preceding product directions subject to the displayed monic normalizations.

## 2. Rank certificate

There are $3+4+7+18+28+18+12=90$ independent parameters. Start with $s_0=7$. At each use update $s_{i+1}=(97s_i+23)\bmod1009$ and take $s_{i+1}\bmod7-3$. Take $t,a,c$ first, then the combinations in order of appearance, from left to right in each formula, and in list order within each combination.

[ten_88.py](ten_88.py) uses standard Python 3.9+ and the product rule. With assertions enabled the certificate gives degrees 20 and 42 for $C,E$, degree-88 coefficient 1, and Jacobian rank 89 modulo 101. Hence some maximal minor over the integers is nonzero and the target has degree exactly 88. The inverse function theorem on that minor gives the required open set.

The independent [ten_88_interpolate.py](ten_88_interpolate.py) uses python-flint and the physical third product above. The total parameter degrees after its cancellation are bounded by 1 for $Q,R$, 3 for $S$, 5 for $H$, 8 for $B,C$, 18 for $D,E$, 38 for $G$, and 39 for the output. Thus a derivative with respect to any one parameter is obtained exactly over $\mathbb F_{101}$ by evaluating at the center and at the 39 successive unit offsets, using
$$
       f'(0)=\sum_{j=1}^{39}(-1)^{j+1}\binom{39}{j}
                                     \frac{f(j)-f(0)}{j}.
$$
This check gives the same rank and leading coefficient. [Replay](ten-88-replay.txt).
