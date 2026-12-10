# Exact planar first cap for activation at most $1/50$

For $m\ge3$ and $0<q=1-S\le1/50$, the exact optimum at cap $1/2$ has three active columns with all-negative equilateral Gram geometry, a common squared length, and a common bias. The optimizer is unique up to relabeling and orthogonal transformations. Write $v=q/3-q^2/4$. The value is
$$
P_{m,2,1-q}(1/2)=(m-3)v+q-3A(q),
$$
where $A(q)$ is the optimized row gain of the [symmetric equilateral model](EQUILATERAL-ALL-SPARSITIES.md).

## Localizing tied competitors

The [first packing jump](SIMPLEX-JUMPS.md) forces exactly three nonzero columns. Equality in Welch's bound fixes all absolute normalized correlations at $1/2$. A unit equilateral trial with zero bias has active loss
$$
\frac38 q^2+\frac18 q^3<\frac{19}{50}q^2 .
$$
The trial reconstructs the empty and singleton supports exactly. On a pair support the two active rows each cost $1/16$ in expectation, contributing $3q^2(1-q)/8$ over all three pairs. On the three-active support the error in a row is $\min(X,T)^2$ for independent uniforms $X,Y,Z$ and $T=(Y+Z)/2$. Integrating the own coordinate gives $T^2-2T^3/3$. Since $\mathbb E T^2=7/24$ and $\mathbb E T^3=3/16$, summing over the three rows gives $1/2$. The verifier also evaluates the trial from the exact row moments.

For a row of squared length $a$, the [conditional own-input bound](ATTAINMENT-AND-PLANAR-JUMPS.md#1-a-common-compact-search-domain) is $(1-a)^2v$ for $a\le1$ and $q(a-1)^2/[3(a+1)^2]$ for $a\ge1$. These exceed the trial's full active loss at the respective endpoints $a=21/25$ and $a=137/100$, uniformly on the stated activation range. Monotonicity away from $1$ gives
$$
21/25<a_i<137/100,\qquad
39/100\le u_{ij}=\tfrac12\sqrt{a_j/a_i}\le16/25 .
$$

Suppose an off-diagonal Gram entry is positive. For its row, write $u=u_{ij}$ and $t=-b_i/a_i$. On the own singleton the preactivation is $a_i(X_i-t)$. For $0\le t<1$, minimizing the conditional squared error over the free amplitude gives $t^2(3+t)/12\ge t^2/4$. Indeed the two moments of the normalized score are $(1-t)^3/3$ and $(1-t)^2(2+t)/6$. At $t\ge1$ the own singleton costs $1/3$.

On the partner singleton the absent row predicts $a_i(uX_j-t)_+$. With $s=t/u$, if $s\le1/3$ this gives conditional loss at least $8a_i^2u^2/81$ by integrating over $[1/3,1]$. If $1/3<s<1/2$, the own singleton contributes at least $u^2/36$ and the partner singleton at least $a_i^2u^2/24$. If $s\ge1/2$, the own singleton alone costs at least $u^2/16$. Each singleton has weight $q(1-q)^2$. With the lower bounds on $u$ and $a_i$, each of the three bounds exceeds the full trial loss. Thus all signed correlations are negative.

## The row comparison and its scaled rectangle

For an all-negative row use the score $R=X-uY-vZ+B$, with the three inputs independent and sparse-uniform. Here $v$ in the score denotes the second ratio and the feature variance above is used only in the loss bounds. Set
$$
H=\mathbb E R_+^2,\qquad C=\mathbb E[X R_+],\qquad G=C^2/H,
$$
with $G=0$ if $H=0$. Optimizing a free nonnegative amplitude yields loss $q/3-G$. Put
$$
p(u)=\frac{4u^2-1}{4u^2+1},\qquad
T=A+\kappa[p(u)+p(v)],\qquad
\kappa=\tfrac12 G_u(q,1/2,1/2,\beta_*(q)),
$$
where $\beta_*(q)$ is the unique symmetric maximizing offset. The exact stationary equation $2C_BH-CH_B=0$, with $B=q^2w$ at the symmetric ratios, gives the certified bounds
$$
1/8\le\beta_*(q)/q^2\le1/5,\qquad
-1/8\le \kappa/q^2\le-1/12 .
$$
The verifier divides the stationary expression by $q^3$ and checks the opposing signs at the endpoints of the $w$ interval. It uses the [exact symmetric profile](EQUILATERAL-ALL-SPARSITIES.md) to identify the root. On the compact ratio box $|p(u)|,|p(v)|<1/4$. The symmetric trial gives $q/3-A<(19/150)q^2$, so
$$
0<T,\qquad q/3-T<(19/100)q^2 .
$$

Suppose a row reaches $G\ge T$ at $B\ge0$. The free amplitude $C/H$ is positive and its loss is at most $(19/100)q^2$. The conditional own-input bound forces $C/H>89/100$, because the loss at any smaller amplitude exceeds $(19/100)q^2$. On the empty support the prediction is $(C/H)B$, so $(1-q)^3[(C/H)B]^2\le(19/100)q^2$. Thus any such row lies in the rectangle
$$
39/100\le u,v\le16/25,\qquad 0\le z=B/q\le51/100.
$$
The [profiled gain monotonicity](SIGN-COMPARISON.md#a-nonnegative-offset-for-the-profiled-row) then handles $B<0$ using the strict bound at $B=0$.

## Positive curvature after scaling

On this rectangle, the lower-chamber moment formulas for the intercept $D=B-uY-vZ$ give polynomial expressions $H^{\rm pol},C^{\rm pol}$ after clearing the positive denominators in $u,v$. The lower formula for the inactive own input remains exact since $0\le B<\min(u,v)$. For an active own input the formulas are
$$
H_1^{\rm pol}(D)=\frac{(1+D)^3-(D_+)^3}{3},\qquad
C_1^{\rm pol}(D)=\frac13+\frac D2-\frac{D^3-(D_+)^3}{6}.
$$
For $D\ge-1$ these agree with the respective integrals. For $D=-1-s$ with $s>0$ both true integrals vanish, while the expressions equal $-s^3/3$ and $s^2/2+s^3/6$. Thus $H^{\rm pol}\le H$ and $C^{\rm pol}\ge C\ge0$ throughout, and the positivity of $T$ implies
$$
TH-C^2\ \ge\ T H^{\rm pol}-(C^{\rm pol})^2.
$$

For the latter expression, substitute $B=qz$ and factor $H^{\rm pol}=q h$, $C^{\rm pol}=q c$, with $h=1/3+q h_1$, $c=1/3+q c_1$. Write $d=(q/3-A)/q^2$, $k=\kappa/q^2$, and $P=p(u)+p(v)$. The checker uses $d\in[0,1/5]$ and $k\in[-1/8,-1/12]$. The expression divided by $q^3$ is
$$
\Psi=\frac{h_1-2c_1}{3}-q c_1^2+(-d+kP)h.
$$
At $q=0$, $h_1-2c_1$ is $z^2+f(u)+f(v)$, where $f(t)=t^2/3-t^3/6=\mathbb E[\min(X,tY)^2]$ for two independent uniforms and $t$ in the ratio box. Indeed the all-empty support contributes $z^2$, the intercept terms of the own singleton cancel in $h_1-2c_1$, and the two supports with its own input and one partner active contribute $f(u),f(v)$. The checker factors off this leading term symbolically. With $J=(h_1-2c_1-z^2-f(u)-f(v))/q$, it evaluates the Hessian as
$$
\operatorname{diag}\left(
\frac{2/3-u+k p''(u)}3,\ \frac{2/3-v+k p''(v)}3,\ \frac23\right)
+q\,D^2_{u,v,z}\left(\frac{J}{3}-c_1^2+(-d+kP)h_1\right).
$$
All bounds use rational intervals. The checker encloses $d,k$ on the stationary bias bracket and bounds the denominator factors of the correction terms individually. It uses the endpoints and the interior minimum at $u=1/2$ to bound $p''(u)$. The exact LDL decomposition certifies positive definiteness on the whole rectangle and activation interval in 22 boxes.

At the equilateral reference $(u,v,z)=(1/2,1/2,\beta_*/q)$, both $\Psi$ and its gradient vanish, by the offset equation and $p'(1/2)=2$. The polynomial agrees with the true moments near this reference. The convex rectangle and the Hessian certificate give $G\le T$, with equality only at that reference. For tied columns $u_{ij}u_{ji}=1/4$ and $p(u_{ij})+p(u_{ji})=0$. Summing the row comparisons thus gives active loss at least $q-3A$. The symmetric model attains it. Equality requires each row at the reference and its amplitude at the unique positive minimizer $C/H$. The remaining zero columns have mean biases, which gives the stated value.

Run the following from the repository root with SymPy installed.

```text
python -B NeuralNetworkResearch/MAIS-O4/verify_sparse_equilateral_first_cap.py --max-activation 1/50
```

The original command without `--max-activation` checks $0<q\le1/1000$ in one Hessian box. It uses the narrower tied-length interval $[24/25,13/12]$ and ratio interval $[15/32,17/32]$, with free amplitude bounded below by $97/100$.

The option `--max-activation 1/100` retains the previous $q\le1/100$ rectangle, with tied lengths in $[89/100,31/25]$, ratios in $[21/50,3/5]$, and $B/q\le1/2$.
