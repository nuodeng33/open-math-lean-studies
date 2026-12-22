# A real comparison using the determinant of the twelve-row block

This note uses the actual seven-product response construction of [SEVEN-COMPETITION §§1–4](SEVEN-COMPETITION.md) for the transition from degree 44 to 56. The errors $\mathcal E_{44},\mathcal E_{56}$ always use the full real same-degree closures. We give a way to remove the test for balanced responses at **all ordinary lower values**. It remains necessary to control the boundary of the divisor test and certain exceptional lower data. These conditions are not proved for all targets.

The comparison uses the determinant on a compact set of normalized responses, including limits of diverging programs. It assumes boundary orientation and two exceptional tests in §4. Under these hypotheses the conclusion is $\mathcal E_{56}\le C\mathcal E_{44}^{\theta}$ for a positive exponent determined by the trial data.

**Key identity.** At a fixed trial divisor there is a signed scalar $\Delta$ and an order $U+\Delta V$ on lower responses. At a convex cancellation the covariance of $U,V$ equals $\Delta$. If the tied responses have the same score, then
$$
                     \Delta(1+\operatorname{Var}V)=0.
$$
It follows that the determinant vanishes and all positive-weight responses have the *same prescribed* $U$. At ordinary lower values this is enough to keep a single unlabelled lower program. At a nonordinary value the identity still applies to every finite same-score tie. We also bound what can happen when a maximizing branch disappears.

## 1. The shared coordinate and the actual responses

Use centered monic degree-56 data $N$ and a centered monic twelve $D$ with coefficient vector $d=(D_{10},D_9,\ldots,D_0)\in\mathbb R^{11}$. Write $Z=\pi_D N$ and
$$
     p_2=Z_{42},\qquad p_3=Z_{41},\qquad p_5=Z_{39}-Z_{42}Z_{41}.
$$
For a real ordinary ordered seven-product program $z$ with centered monic output $Z_z$, let $U,V$ be its octic entries $H_6,H_5$ and write $L=X^4+lX^2+eX$. The first four products supply the space
$$
             \mathcal V=\langle1,X,X^2,X^4,H,HL\rangle.
$$
Let $\mathcal W=\mathcal V+\langle P_1,P_2\rangle$ after the two real marks. Take the actual monic twelve $\widehat D\in\mathcal V$ matching the five trial entries at degrees $8,4,2,1,0$. The first six response components $a$ are the entries of $D-\widehat D$ at $10,9,7,6,5,3$. For the other five components choose $w\in\mathcal W$ matching $\rho_{\widehat D}N$ by $\rho_{\widehat D}w$ on rows $0,1,2,4,8,10,11$, using the seven columns $1,X,X^2,X^4,H,P_1,P_2$. Use the usual nonzero minor guard. The five remaining discrepancies $b$ are the coefficients of $\rho_{\widehat D}N-\rho_{\widehat D}w$ at $9,7,6,5,3$. Write $R=(a,b)$.

For $(N,d)$ in fixed bounded sets the actual lift estimate is
$$
       \operatorname{dist}(N,K_{56,39})
               \le C\big(\|Z_z-Z\|+\|R\|\big)
             \quad\text{if }\|R\|\le1.                               \tag{1}
$$
Indeed use $\widehat D(Z_z-\pi_{\widehat D}w)+w$ with $\pi_{\widehat D}\mathcal W\subseteq\mathcal V$. The error is bounded by the residual norm plus $\|\widehat D\|_1\|Z_z-\pi_{\widehat D}N\|$. Monic division is polynomial in the coefficients, and the divisors are bounded when $\|R\|\le1$. This uses no bound on the parameters of the marks or on the inverse of their residue matrix.

Define the trial block, its determinant, and the candidate and trial scores by
$$
 \begin{split}
 U_* &= p_2-3D_{10},\qquad V_*=p_3-3D_9,\\
 W_* &= (3p_5+p_2p_3)/4-3D_7,\qquad
           \Delta=W_*-U_*V_*,\\
 S&=U+\Delta V,\qquad S_*=U_*+\Delta V_* .
 \end{split}                                                        \tag{2}
$$
At $Z_z=Z$, the logarithmic drops give $[Z]=4[H]+3[L]$. In particular $3l=p_2-4U$, $3e=p_3-4V$, and $H_3=UV+(p_5+3le)/4$. A monic twelve in $\mathcal V$ has entries $(U+l,V+e,H_3+Ue+Vl)$ at the three tested rows. Thus
$$
                 3(a_{10},a_9,a_7)
                     =(U-U_*,V-V_*,UV-W_*).                         \tag{3}
$$
The relation remains true up to $O(\|Z_z-Z\|)$ for nearby outputs **uniformly in $U,V$**. Simply use the three heads of $Z_z$ in the first line of (2) and in $W_*$. The right-side changes are independent of the program parameters. This uniformity will be used at limits.

This is precisely the common rank-one direction of the twelve in the fixed-head chart. Its normalized matrix has first row $(1,U)$ and second row $(V,UV)$. At an exact match the trial matrix has last entry $W_*$ and therefore $\Delta=0$.

## 2. Cancellation at a nonordinary point

Fix $(N,d)$. Suppose a finite set of limiting responses $R_i$ satisfies (3), and positive weights of sum one make $\sum\lambda_i R_i=0$. No boundedness of inverse programs is assumed. With expectation in these weights,
$$
            \mathbb E U=U_*,\quad \mathbb E V=V_*,\quad
            \mathbb E UV=W_*,\quad \mathbb E S=S_*.
$$
Consequently
$$
 \begin{aligned}
  \operatorname{Cov}(U,V)&=\Delta,\\
  \operatorname{Cov}(U,S)&=\operatorname{Var}U+\Delta^2,\\
  \operatorname{Cov}(V,S)&=(1+\operatorname{Var}V)\Delta .          \tag{4}
 \end{aligned}
$$
If all scores are equal, $\Delta=0$ and $U=U_*$ throughout. More generally if $w=\max S_i-\min S_i$, then
$$
 \left(\sqrt{\operatorname{Var}U}-w/4\right)^2+\Delta^2\le w^2/16 .
                                                                         \tag{5}
$$
Use $\operatorname{Var} S\le w^2/4$ in the second covariance identity. Thus $|\Delta|\le w/4$, with a variance estimate even when $\Delta$ vanishes. For a cancellation supported on two points, the first identity gives
$$
              \Delta=\lambda(1-\lambda)(U_1-U_2)(V_1-V_2).
$$
In particular at $\Delta=0$ a pair must agree in at least one of the two slope coordinates. For equal scores it must agree in $U$.

There is a stable version before passage to limits. If $\|Z_{z_i}-Z\|\le\epsilon$ and $\|\sum\lambda_i R_i\|\le\epsilon$, the three moment identities have errors $O(\epsilon)$ on compact trial data. Since the two means remain bounded, all centered covariance identities in (4) have errors $O(\epsilon)$ as well, without a variance bound on either slope. The argument of (5) then gives
$$
 \left(\sqrt{\operatorname{Var}U}-w/4\right)^2+\Delta^2
                           \le w^2/16+C\epsilon.
$$


## 3. A bounded response that retains the determinant at infinity

Normalizing the whole vector $R$ to length at most one would lose (3) when $R$ tends to infinity. Instead put
$$
        \psi(s)=s/\sqrt{1+s^2},\qquad
        x=\psi(U-U_*),\quad y=\psi(V-V_*),\quad \delta=\psi(\Delta).
$$
Use the following eleven-component response and accompanying scalar score.
$$
 \begin{aligned}
  r&=(x,y,xy-\delta,\psi(a_6),\psi(a_5),\psi(a_3),\psi(b_9),\psi(b_7),\psi(b_6),\psi(b_5),\psi(b_3)),\\
  s&=x+\delta y .                                                    \tag{6}
 \end{aligned}
$$
In particular $r_3$ in this ordered list is recomputed as indicated. It is not a radial rescaling of the old response. Its first three entries are the difference between the variable rows of two matrices
$$
               \begin{pmatrix}1&x\\y&xy\end{pmatrix},
               \qquad
               \begin{pmatrix}1&0\\0&\delta\end{pmatrix}.
$$
Their determinants are $0$ and $\delta$ on the whole compact closure, even when $x$ or $y$ reaches an endpoint. Values of $\psi$ in the remaining entries likewise have finite limits along subsequences without a bound on any operand or residue coefficient.

On any compact trial set, if $\|Z_z-Z\|\le\epsilon$ and $\|r\|\le\eta$ with $\epsilon,\eta$ sufficiently small, then
$$
                        \|R\|\le C(\eta+\epsilon).                  \tag{7}
$$
Indeed $|x|,|y|\le\eta$ and $|\delta|\le\eta+\eta^2$. The inverse of $\psi$ is Lipschitz near zero. This bounds $|U-U_*|,|V-V_*|,|\Delta|$ and the last eight uncompressed entries by $O(\eta)$. Boundedness of the trial slopes now gives $UV-W_*=O(\eta)$, so (3) gives (7). At exact lower data the two zero sets agree. No guard has been discarded in this replacement.

At any convex cancellation of the bounded responses in (6), including their limits at a common trial, one has
$$
 \mathbb E x=\mathbb E y=\mathbb E s=0,\qquad
 \mathbb E xy=\delta,\qquad
 \operatorname{Cov}(x,s)=\operatorname{Var}x+\delta^2,\qquad
 \operatorname{Cov}(y,s)=(1+\operatorname{Var}y)\delta .             \tag{8}
$$
For any interval $[m,M]$ containing all positive-weight scores we have $\operatorname{Var}s\le -m M$ by averaging $(s-m)(M-s)\ge0$. Therefore
$$
   (\operatorname{Var} x+\delta^2)^2\le -m M\operatorname{Var}x .
                                                                         \tag{9}
$$
If the scores are not all zero, then necessarily $m<0<M$ and $-mM\ge4\delta^2$, including when $\operatorname{Var}x=0$. If all scores vanish then $\delta=0$ and $x=0$ at every positive-weight point. In particular all those points have $U=U_*$ in the sense of limits, even when other coordinates escape to infinity.

## 4. Only two exceptional tests besides boundary orientation

Take $N$ in a compact centered monic box $\mathcal B$ containing the bounded representatives used in [SEVEN-COMPETITION §4](SEVEN-COMPETITION.md), for example $|N_j|\le1$ at degrees $0,\ldots,54$. A fixed compact ball in the skew normalization of [SKEW-SLICE §1](SKEW-SLICE.md), followed by centering, works as well. Use a continuous semialgebraic trial map $d=d(N,\xi)$ with $\xi$ in the closed unit ball $B\subset\mathbb R^{11}$. In particular the trial divisors are bounded. For the qualitative test one may work separately at each $N$.

Only ordinary lower programs with nonzero lower differential and residue pivot are used in making proposals. Let $\mathcal C(N,\xi)$ be the compact set of all limits of $r$ as $(N',\xi')\to(N,\xi)$ in the specified domain and $\|Z_z-Z'\|\to0$, with $Z'=\pi_{d(N',\xi')}N'$ and proposals as above. This is a closed graph on the compact parameter set. It may have empty fibers. The definition can be implemented by taking the closure after appending the scalar lower discrepancy and then setting that discrepancy to zero. In particular the graph is semialgebraic.

For $\epsilon>0$ let $m_\epsilon(N,\xi)$ be the supremum of $s$ over ordinary proposals with $\|Z_z-Z\|<\epsilon$, using $-2$ for an empty set. Put
$$
 m(N,\xi)=\liminf_{(N',\xi',\epsilon)\to(N,\xi,0^+)}
                    m_\epsilon(N',\xi'),\qquad
 M(N,\xi)=\limsup_{(N',\xi',\epsilon)\to(N,\xi,0^+)}
                    m_\epsilon(N',\xi').
$$
These are semialgebraic lower and upper semicontinuous functions respectively. If $\mathcal C$ is nonempty, $M$ is exactly the maximum of $s$ on $\mathcal C$. In one direction use a convergent subsequence of nearly maximizing proposals. For the other, a sequence defining a member of $\mathcal C$ can always be taken with tolerances slightly larger than its discrepancies, still tending to zero. Define
$$
             \mathcal M(N,\xi)=\{r\in\mathcal C(N,\xi):s\ge m\}.
$$
Here $s$ is read from the first two entries by (6). This set has compact graph by lower semicontinuity of $m$. If convenient one can replace $m$ in the tests by the weaker lower bound given by the supremum of $s$ over ordinary exact proposals, with value $-2$ when none exists. Indeed each genuine regular inverse persists at nearby lower targets by the inverse function theorem and all open guards persist. The interval in (9) can be taken to be $[m,M]$ for members of $\mathcal M$.

Choose continuous semialgebraic maps $Q(N,\xi)$ with values in $\operatorname{GL}_{11}(\mathbb R)$ on the whole domain and $b(N,\xi)$ with values in $S^{10}$ on its ball boundary. Require that the latter have nonzero degree in $\xi$ for each $N$. The following tests suffice.

* **Boundary orientation.** For every member of $\mathcal M$ with $r\ne0$ on the boundary, require $\langle b,Qr\rangle>0$.
* **Activation.** Only where $m<0<M$ and $-mM\ge4\delta^2$, exclude convex cancellations of at most twelve nonzero members of $\mathcal M$ with at least two different positive-weight scores. It suffices to check those satisfying (9).
* **Coincident first slopes.** Only where $\Delta=0$, restrict to members of $\mathcal M$ with $x=0$. After deleting the first and third coordinates, exclude convex cancellations of at most ten nonzero vectors from this list in $\mathbb R^9$.

In the second test a cancellation requires both positive and negative scores. In the last test the two deleted entries are already zero. Thus the bound ten follows from the elementary convex hull theorem in dimension nine. The last test is automatic whenever the list has at most one distinct response, including if the sole response is zero. It is enough, for example, that these limiting responses come from the same ordinary unlabelled state, with its nonzero residue pivot. They then have the same octic, the same $\mathcal V,\mathcal W$, the same $\widehat D$ and the same projected residue. At a degenerate pivot the actual limiting responses must be checked.

In particular **neither of the two interior tests needs to be performed at an ordinary lower value** where all the inverse sheets are finite, unramified, in the guarded charts and separated as unlabelled states by $U$. These are the ordinary open conditions of [SEVEN-COMPETITION §6](SEVEN-COMPETITION.md), including the pivot for each sheet. There all limiting proposals give actual ordinary sheets, hence $m=M$ when the real fiber is nonempty. The last test is automatic by the separation. The argument also works on a multiply connected ordinary open set. Its use beyond that open set is that only **a strict jump straddling zero with the required size** or a **collision at the prescribed first slope on a single determinant equation** can cause a false cancellation. These statements include unbounded programs and responses, through the compact coordinates (6).

## 5. Proof of the comparison

For $\epsilon>0$ and at each $(N,\xi)$ consider all ordinary proposals with lower discrepancy strictly less than $\epsilon$. Where this list is nonempty, keep every proposal with score strictly within $\epsilon$ of the supremum over that list. Use the closure of their graph $(N,\xi,r)$ at this fixed tolerance. This avoids any assumption that a maximizer exists. For $\epsilon\downarrow0$ every cluster point belongs to $\mathcal M$. Indeed its membership in $\mathcal C$ follows by definition. The limiting winning score is at least the joint lower limit $m$ by definition. This also proves the claim when taking the closures at individual positive tolerances, by diagonal approximation.

At any parameter no convex combination of at most twelve nonzero vectors from $\mathcal M$ can vanish under the hypotheses of §4. Remove terms of zero weight. The scores have mean zero by (8). Either a strict sign change occurs and (9) applies, or every positive-weight score vanishes and the last test applies. This proves the claim, also on the boundary.

Define $J(\epsilon)$ to be the supremum of the following quantities on the closed graph at tolerance $\epsilon$, allowing $N$ and $\xi$ to vary.

* Use $\|r\|$ for a single point on the boundary with $\langle b,Qr\rangle\le0$.
* Use $\min_i\|r_i\|$ for a convex cancellation of at most twelve responses at the same $N,\xi$.

Take zero if no such configuration exists. These are compact semialgebraic tests, so $J$ is semialgebraic. We have $J(\epsilon)\to0$. Otherwise compactness supplies a limiting boundary violation or a limiting cancellation of nonzero vectors. The first is prohibited by the strict boundary test, and the second by the preceding argument. For cancellations the limit may give some zero weights, which can be removed. By polynomial growth of bounded one-variable semialgebraic functions tending to zero there is $a>0$ with $J(\epsilon)\le C\epsilon^a$. One direct proof multiplies the nonzero polynomials in a sign description of the graph of $J$ to obtain a nontrivial polynomial vanishing there. Divide out the largest common power of $\epsilon$. At zero in the first variable the resulting polynomial in the second variable has some finite order of vanishing $k\ge1$ at zero. Thus $cJ(\epsilon)^k\le C'\epsilon$ for small positive $\epsilon$, which suffices.

If $C_0\mathcal E_{44}<\epsilon$, every point of every trial ball has a proposal by [SEVEN-COMPETITION §§1–2](SEVEN-COMPETITION.md), using the full seven-product error at the bounded quotients. In particular the extra pivot test does not lose approximating power, as it excludes only a proper algebraic subset for each trial. At each fixed $N$ there must be a boundary violation or a cancellation on the closed graph. Otherwise make continuous convex combinations of arbitrarily fine samples of the nonempty response fibers on $B$ using partitions of unity, then apply $Q$. For sufficiently fine covers the resulting maps have no zeros and pair strictly positively with $b$ on the boundary. If this fails, reduce each convex combination to at most twelve terms, pass to a convergent subsequence of the points and of the participating responses, and use the closed graph. This gives a forbidden zero combination or a boundary violation. Normalization would now extend a sphere map homotopic to $b$ across the ball, contradicting its degree.

We conclude that every tested $N$ has a point with $\|r\|\le J(\epsilon)$. For small $\epsilon$ this gives an original response of size $O(J(\epsilon)+\epsilon)$ along approximating proposals, by (7). By (1) and continuity of distance, the receiving error there is at most $C(J(\epsilon)+\epsilon)$. This uses the definition of the closed graph even when the winning parameters themselves do not converge. On the compact box we have thus obtained $O(\epsilon^{a'})$ for $a'=\min(1,a)$, uniformly in $N$.

The ordinary sphere normalization in [SEVEN-COMPETITION §4](SEVEN-COMPETITION.md) or [SKEW-SLICE §2](SKEW-SLICE.md) gives
$$
                \mathcal E_{56}\le C_1\mathcal E_{44}^{\,2a'/53}.
$$
For positive small $\mathcal E_{44}$ take $\epsilon=2C_0\mathcal E_{44}$, at zero take a limit, and for larger values use the unit bound with the fixed threshold. The constants use the data of the tests independently of either unknown error. If instead the trial map and tests are chosen separately with no uniform bounds for a dense set of $N$, compactness at each such target and passage to zero still give $\mathcal E_{44}=0\Rightarrow\mathcal E_{56}=0$. In that version take the graph with that target held fixed.

This is a conditional sufficient result. The angular calculation does not establish the boundary orientation or rule out the two exceptional tests for every target.
