# Exact rational phase queries for O51

`query_phase.py` classifies the tied, freely biased model at a rational triple $I>0, 0<S<1, \lambda>0$. It reports `mixed-beats-pure`, `pure-only`, `mixed/pure-tie`, or `unknown`. The mixed comparison allows both balanced and tilted opposite-sign weights. The [sign and attainment results](GLOBAL-STRUCTURE.md) reduce the global comparison to these weights and the best pure networks. If $I=1$, both pure axes have the same minimum.

## Reproduce

Use Python 3.9 or later from the `MAIS-O51` directory. Rational trials, analytic pure bounds and `bounds` use the standard library. Install Z3 in an isolated environment for the remaining queries and the face verifier. The commands below use PowerShell and the available isolated tools directory.

```powershell
$o51Python = 'E:/mais-neural-env/Scripts/python.exe'
& $o51Python -m pip install --target E:/mais-neural-env/o51-z3 z3-solver==4.15.4.0
$env:PYTHONPATH = 'E:/mais-neural-env/o51-z3'
& $o51Python -B verify_global_structure.py
& $o51Python -B verify_phase_query.py
& $o51Python -B query_phase.py classify 2/3 9/10 1/100 --force-solver
& $o51Python -B query_phase.py classify 2/3 9/10 1011/50000
& $o51Python -B query_phase.py classify 2/3 9/10 809/50000 --witness 7/20,1/250,27/200
& $o51Python -B query_phase.py bounds 2/3 9/10 --witness 7/20,1/250,27/200
```

Inputs can use integers, fractions or terminating decimals. `--witness T,H,K` adds a normalized mixed trial and can be repeated. `--force-solver` runs the full chamber comparison directly. `--timeout-ms` sets the shared checking budget (default 15000), and `--face-ms` caps individual solver calls (default 500). A timeout yields `unknown` unless a decisive witness has already been found. Reduce `--face-ms` to sample more chambers within a short total budget. `--smt2 strict`, `--smt2 tie` and `--smt2 variance` print the respective exact SMT-LIB queries. An exported chamber query combines all the chambers in a single disjunction. The program normally checks them individually, so timings for the two routes can differ.

## Exact comparisons

Write $q=1-S$, $v=q/3-q^2/4$, $B=\min(1,I)v$, $C=(1+I)q/3$, and $K=C-B$. For $t>0$ and normalized biases $h,k$, the mixed scale is $s=M/(D+2\lambda t^2)$ whenever $M>0$. The reconstruction parameters are $w=\pm(\sqrt s,-t\sqrt s)$ and $b=(sh,stk)$. The best energy along this ray is $C-M^2/(D+2\lambda t^2)$. Exact rational witnesses are checked both by the corner formula and by the independent clipped-square quadrature in `verify_global_structure.py`. Each witness includes the rational scale, energy and gap to $B$. An algebraic equality witness, when returned, records exact Z3 root expressions for $t,h,k$.

Each ray provides the rational lower bound $(M^2/K-D)/(2t^2)$ on the disappearance threshold when that expression is positive. At its endpoint the profiled ray has energy $B$. At every smaller positive penalty the same normalized ray beats $B$. The endpoint trial alone leaves open whether a different ray beats $B$ there. `bounds` compares finitely many deterministic trials and any supplied witnesses. Failure of these trials gives the trivial lower bound zero.

The full solver uses [the profiled polynomial](GLOBAL-STRUCTURE.md#3-the-two-normalized-moments) $P^2-24Kt(Q+48\lambda t^3)$. The implementation shares the moment numerators `12*a*g*T` and `24*a*a*g*U` with the existing checker. Substituting $(a,g)=(1,-t),(t,-1)$ gives $P=-(U_{1,\mathrm{num}}+I U_{2,\mathrm{num}})$ and $Q=-2(T_{1,\mathrm{num}}+It^2T_{2,\mathrm{num}})$. Each row has four closed bias chambers after excluding the dead row. A dead row alone costs at least $\min(1,I)q/3>B$, so competitive points satisfy $h>-1, k>-t$. The two tilt splits include $t=1$, and they cover every corner and boundary where a level is zero. At such a corner, including or excluding its power gives the same value. Across the 32 chamber pairs the program searches for a positive polynomial, and after strict UNSAT it searches for zero. A tie requires strict UNSAT and equality SAT. Pure-only requires both searches to be UNSAT, or a pure bound that rules out every mixed energy at most $B$.

### Variance and nuisance bounds

For a row of own squared weight $a$, let $A=\min(1,a)$ and let $c=|w_1w_2|$. Conditioning on the other feature gives row risk $L\ge v(1-A)^2$. For $a\le1$, the residual between any $x\ge y$ increases by at least $(1-a)(x-y)$. The independent-copy identity for variance gives the bound. On the disjoint mixture components where the nuisance input is an atom and where both inputs are uniform, the bound improves to

\[
L\ge S v(1-A)^2+q^2 H(c),\qquad
H(c)=\begin{cases}c^2/12-c^3/48,&0\le c\le 2,\\ 1/3-1/(3c),&c\ge2.\end{cases}
\]

To obtain $H$, allow an unrestricted intercept at each uniform target $x$. Reversing the nuisance coordinate covers either sign, so the preactivation is uniform on an interval of width $c$. For $x\le c/2$, the best upper endpoint is $2x$, and the error is $x^2-4x^3/(3c)$. For $x\ge c/2$, the best interval is centered at $x$ and the error is $c^2/12$. Integration over $x\in[0,1]$ gives the displayed formula. This is the nuisance calculation used in [O45](../MAIS-O45/OVERCOMPLETE-TRANSFER.md#2-the-trained-mixed-state-has-a-weak-column).

Let $J=\max(1,I)$, $m=\min(1,I)$, and $\theta=\min(1,(1-m/J)/q)$. Blend the two lower bounds for the more important row, placing weight $\theta$ on the one with nuisance cost. The coefficient $J(1-\theta q)\ge m$. With $A,D$ the capped squared weights, every mixed energy is thus at least

\[
B[(1-A)^2+(1-D)^2]+2\lambda c^2 + J\theta q^2 H(c),\qquad c^2\ge AD.
\]

For $I\ne1$, set $U=\max(0,B-J\theta q^2/32)$. For $0<c<1$, $H(c)>c^2/16$. At $\lambda\ge U$ the displayed lower bound is strictly greater than $B[(1-A)^2+(1-D)^2+2AD]\ge B$. For $c\ge1$, $H(c)\ge1/16$, so the penalty and nuisance terms alone are at least $2B>B$. This gives pure-only at $U$ and above, including a zero-threshold region when $J\theta q^2/32\ge B$. When $I=1$, the [variance equality argument](WEIGHTED-BOUNDARY.md) gives pure-only at $U=B$. These upper bounds allow every sign and bias.

Between the analytic bounds, the solver first checks a necessary condition for a competitive mixed network. It tests all four combinations of the two row lower bounds, adds $2\lambda c^2$ to each weighted sum, and requires every sum to be at most $B$. The three variables are $A,D,c$. It requires $A,D\in[0,1]$, $c>0$, $c^2\ge AD$, and equality $c^2=AD$ when neither weight is capped. For $c\ge2$ it uses $H(c)\ge1/6$. UNSAT rules out every competitive mixed network, including an equality case. SAT only signals that the full chamber test is still needed.

### Trust and run results

An analytic result uses the inequalities above. A rational mixed witness can be reproduced with exact arithmetic using the printed parameters. `unsat` from the solver is a Z3 QF_NRA result over rational coefficients, with the encoded chamber conditions or variance relaxation as its scope. The SMT-LIB export supports replay. No standalone proof object or independent formal check of solver internals is supplied. See [Programming Z3](https://z3prover.github.io/papers/programmingz3.html#sec-nlsat).

On Python 3.12.14 and Z3 4.15.4, the moment checker reported 150 independent moment comparisons. The phase checker reported 328 active face comparisons including coincident knots at $t=1$, a strict rational witness, a rational equality-gate check, variance UNSAT, and the cutoff boundaries. The equality-gate check pins the known mixed ray and checks the equality polynomial. A global tie would also require rejection of all strict competitors. See the [execution log](PHASE-QUERY-RUNS.txt).

| $I,S,\lambda$ | Query | Observed outcome |
| --- | --- | --- |
| $2/3,9/10,1/100$ | `--force-solver` | Strict SAT in the first chamber. The rational witness $t=1/2,h=k=0,s=2145/2179$ has $E=94871/5020416<B=37/1800$. |
| $2/3,9/10,1011/50000$ | Default | Variance relaxation UNSAT, so pure-only. This penalty is below the analytic upper bound $583/28800$. |
| $2/3,9/10,809/50000$ | `--witness 7/20,1/250,27/200` | Rational mixed trial, with a positive gap of $10070849500731715691/6602231780827128906250000$. |
| $1/2,1/2,17/384$ | Default | Pure-only at the improved analytic cutoff. |
| $1,1/2,5/48$ | Default | Pure-only at the equal-importance variance boundary. |
| $1/100,1/2,1/100000$ | Default | Pure-only in the zero-threshold region. |
| $2/3,9/10,19/1000$ | `--timeout-ms 2000 --face-ms 200` | Variance relaxation SAT. The full strict search returned `unknown`. |

The first three mixed and pure comparisons at $I=2/3,S=9/10$ give the exact bracket $809/50000<\lambda_{\rm pure}\le1011/50000$, or $0.01618<\lambda_{\rm pure}\le0.02022$. The tighter rational ray endpoint is $23910806591688231715691/1477177734375000000000000\le\lambda_{\rm pure}$. The ray was located by searching nearby rational trial parameters, then tested by polygon quadrature. The certificate at the upper endpoint uses the variance relaxation. These are individual queries. The full determinant decomposition and a full finite-sparsity phase surface remain unevaluated. Chamber solving near the threshold can have much higher cost than finding a strict witness or proving UNSAT for the low-degree relaxation.
