# FR-03 — rigorous results (with complete proofs)

Everything in this file is proved below; numerics are in numerics.md and are evidence only.
Statements marked **(known)** are in the literature and are re-proved only for completeness;
statements marked **(new here)** are, to my knowledge (bounded literature search, 2026-12-16), not in
the literature or the repository. Machine-checked parts are listed in lean/README.md.

## 0. Notation

* $p\equiv 1 \pmod 4$ prime, $\chi$ the Legendre symbol with $\chi(0)=0$, $e_p(x)=e^{2\pi i x/p}$,
  $Q$ the nonzero squares, $\mathcal N$ the non-squares; $\chi(-1)=1$.
* $g=\sum_{t\in\mathbb F_p}\chi(t)e_p(t)$, the quadratic Gauss sum. We only use $g^2=\chi(-1)p=p$
  (so $g=\pm\sqrt p$ is real); Gauss's sign theorem gives $g=+\sqrt p$, used only to fix signs in prose.
* $\phi_x$ ($x\in\mathbb F_p$) and $\phi_\infty$ are the columns of $\Phi_p$; $\langle u,v\rangle=\sum_i\overline{u_i}v_i$.
* $A=(\chi(x-y))_{x,y\in\mathbb F_p}$ (Seidel-type matrix of the Paley graph); $A_S$ its principal submatrix on $S\subseteq\mathbb F_p$; $\|\cdot\|$ is the spectral norm.
* $\rho_K(p)=\max_{S\subseteq\mathbb F_p,\ |S|\le K}\lambda_{\max}(A_S)/\sqrt p$.

## 1. Gram matrix and spectral facts  (known; Lean: PaleyFrame/Gram.lean)

**Theorem 1.**
(a) $\|\phi_x\|=\|\phi_\infty\|=1$; $\langle\phi_\infty,\phi_x\rangle=p^{-1/2}$; for $x\ne y$,
$\langle\phi_x,\phi_y\rangle=\dfrac{g}{p}\chi(x-y)\ \big(=\chi(x-y)/\sqrt p\big)$.
(b) $\Phi_p\Phi_p^*=2I_N$, hence $\sigma_{\max}((\Phi_p)_S)^2\le 2$ for every $S$.
(c) $Ae_t=\chi(t)\,g\,e_t$ for $e_t(x)=e_p(tx)$; so $A$ has eigenvalues $\pm\sqrt p$ (multiplicity $(p-1)/2$ each) and $0$ (constants).
(d) $A^2=pI-J$.

*Proof.* (a) $\overline{\Phi_{rx}}\Phi_{ry}=\frac2p e_p(r(x-y))$ for $r\in Q$ and $\frac1p$ for row $0$.
For $h\neq0$: $\sum_{r\in Q}e_p(rh)=\frac12\sum_{r\ne0}(1+\chi(r))e_p(rh)=\frac12(-1+\chi(h)g)$, because
$\sum_{r\neq 0}e_p(rh)=-1$ and $\sum_r\chi(r)e_p(rh)=\chi(h)\sum_s\chi(s)e_p(s)=\chi(h)g$ ($s=rh$, $\chi(h)^{-1}=\chi(h)$).
So $\langle\phi_x,\phi_y\rangle=\frac1p+\frac2p\cdot\frac{-1+\chi(x-y)g}2=\frac{g\chi(x-y)}p$. For $h=0$ the same
computation with $|Q|=(p-1)/2$ gives $\|\phi_x\|^2=\frac1p+\frac{p-1}p=1$. The $\infty$ statements are immediate.
(b) Row $0$: $\sum_j|\Phi_{0j}|^2=p\cdot\frac1p+1=2$; rows $r,r'\in Q$: $\frac2p\sum_j e_p((r'-r)j)=2\delta_{rr'}$;
row $0$ vs row $r$: $\frac{\sqrt2}{p}\sum_j e_p(-rj)=0$ (the $\infty$ entry of row $r$ is $0$). So
$\|(\Phi_p)_S\|\le\|\Phi_p\|=\sqrt2$.
(c) $(Ae_t)(x)=\sum_h\chi(h)e_p(t(x-h))=e_p(tx)\sum_h\chi(h)e_p(-th)=\chi(-t)g\,e_t(x)$ and $\chi(-t)=\chi(t)$.
(d) $(A^2)_{xy}=\sum_z\chi(x-z)\chi(z-y)$: $p-1$ if $x=y$, and $\sum_{u}\chi(u)\chi(h-u)=-\chi(-1)=-1$ if $h=x-y\ne0$. $\square$

Numerical check of (a),(b) against the explicit matrix: scripts/paley.py (errors ~1e-14 for p ≤ 101).

## 2. Exact reduction of FR-03 to one spectral quantity  (standard reduction, written out precisely)
*Not new:* BFMW 2013 §5 already writes $\Phi^*\Phi=I+\mu\mathcal S$ ($\mathcal S$ the Seidel matrix) and reads restricted-isometry constants off principal submatrices; Satake (2021, 2024) uses the same Gram identity. What is added here is only the precise bookkeeping with $\kappa_2$, the $\infty$ column, the dilation symmetry and the exact quantifiers of FR-03.

**Theorem 2.** Let $K\le (p+1)/2$ and $n\in\mathcal N$.
1. $A_{nS}=-A_S$ under $x\mapsto nx$; hence $\rho_K=\max_{|S|\le K}\|A_S\|/\sqrt p=\max_{|S|\le K}(-\lambda_{\min}(A_S))/\sqrt p$.
2. For every column set $S$ with at most $K$ finite labels, whenever $\rho_K+\sqrt{K/p}<1$,
   $$\kappa_2((\Phi_p)_S)^2\le \frac{1+\rho_K+\sqrt{K/p}}{1-\rho_K-\sqrt{K/p}} .$$
3. There is a finite $S$ with $|S|\le K$ and $\kappa_2((\Phi_p)_S)^2\ge 1/(1-\rho_K)$ ($=\infty$ if $\rho_K=1$).
4. Consequently FR-03 holds **iff** there are $\varepsilon\in(0,\tfrac12)$, $c>0$ with
   $\limsup_{p\to\infty,\ p\equiv1(4)}\rho_{\lfloor cp^{1/2+\varepsilon}\rfloor}(p)<1.$

*Proof.* 1. $\chi(nx-ny)=\chi(n)\chi(x-y)=-\chi(x-y)$.
2. The Gram matrix of the finite part is $G_0=I+\frac gp A_{S_0}$ (Theorem 1a), with eigenvalues in
$[1-\rho_K,1+\rho_K]$ by part 1. If $\infty\in S$, $G=\mathrm{diag}(1,G_0)+E$ with $E=\begin{pmatrix}0&u^*\\u&0\end{pmatrix}$,
$u=p^{-1/2}\mathbf 1$, $\|E\|=\|u\|=\sqrt{|S_0|/p}$; Weyl's inequality puts the eigenvalues in
$[1-\rho_K-\sqrt{K/p},\,1+\rho_K+\sqrt{K/p}]$, and $\kappa^2=\lambda_{\max}(G)/\lambda_{\min}(G)$.
3. Pick $S$ attaining $\rho_K$ and put $S'=nS$ if $g>0$ ($S'=S$ if $g<0$). Then $\lambda_{\min}(G_{S'})=1-\rho_K$ and
$\lambda_{\max}(G_{S'})\ge G_{xx}=1$.
4. "If": take $\delta$ with $\rho\le1-2\delta$ for $p\ge p_0$ and $p_0$ so large that $\sqrt{K/p}\le\sqrt c\,p^{(\varepsilon-1/2)/2}\le\delta$; part 2 gives $\kappa\le\sqrt{2/\delta}$. "Only if": part 3 gives $1-\rho_K\ge C^{-2}$. $\square$

*Remark (Fourier form).* With $\hat f(t)=\sum_xf(x)e_p(-tx)$ and $E_X(f)=\sum_{t\in X}|\hat f(t)|^2$, Theorem 1c and Parseval give
$$1-\frac{\langle A f,f\rangle}{\sqrt p\,\|f\|^2}=\frac{E_{\{0\}}(f)+2E_{\mathcal N}(f)}{E_{\mathbb F_p}(f)}\qquad(g=\sqrt p).$$
So FR-03 is equivalent to a **robust uncertainty principle**: some $\delta>0$ such that every $f$ with
$|\mathrm{supp} f|\le cp^{1/2+\varepsilon}$ puts at least a $\delta$-fraction of its Fourier energy on $\{0\}\cup\mathcal N$
(and, by dilation, on $\{0\}\cup Q$). Tao's exact uncertainty principle ($|\mathrm{supp}f|+|\mathrm{supp}\hat f|\ge p+1$)
gives only the qualitative $\rho_K<1$ for $K\le(p+1)/2$, i.e. the known full-spark property
(Alexeev–Cahill–Mixon; BFMW 2013 Lemma 22).

## 3. What FR-03 would imply (calibration)  (Lean: 3(a') and the clique case of 3(b), in bounded-$\kappa$ form)

**Theorem 3.** Let $\rho=\rho_K(p)$.
(a) For all $A,B\subseteq\mathbb F_p$ with $|A\cup B|\le K$: $\big|\sum_{a\in A,b\in B}\chi(a-b)\big|\le\rho\sqrt{p|A||B|}$.
(a') If $\kappa_2((\Phi_p)_{S})\le C$ for every finite $S$ with $|S|\le K$, then for all such $S$:
$\big|\sum_{x,y\in S}\chi(x-y)\big|\le(1-C^{-2})\sqrt p\,|S|$. (Bounded-$\kappa$ analogue of Satake 2024, Lemma 28.)
(b) Every clique or independent set of the Paley graph of size $k\le K$ has $k-1\le\rho\sqrt p$; under the hypothesis of (a'), $k-1\le(1-C^{-2})\sqrt p$.
(c) For every subgroup $H\le Q$ of order $d\le K$ and every character $\psi$ of $H$:
$\big|\sum_{h\in H}\chi(1-h)\psi(h)\big|\le\rho\sqrt p$, and this sum equals $\frac1m\sum_{\eta|_H=\psi}J(\chi,\eta)$ ($m=(p-1)/d$,
$J(\chi,\eta)=\sum_x\chi(1-x)\eta(x)$): an average of $m$ Jacobi sums, all of modulus $\sqrt p$ except at most two equal to $-1$.

*Proof.* (a) The sum is $\mathbf 1_A^{\top}A_{A\cup B}\mathbf 1_B$ and $\|A_{A\cup B}\|\le\rho\sqrt p$ by Theorem 2.1.
(a') Write $\kappa\le C$ as $a\|v\|^2\le\|\Phi_Sv\|^2\le C^2a\|v\|^2$ ($a=\sigma_{\min}^2$). Unit columns give $a\le 1\le C^2a$; $v=\mathbf 1_S$ gives
$|S|+\frac gp T\ge a|S|\ge C^{-2}|S|$ with $T=\sum_{x,y\in S}\chi(x-y)$. Applying this to $nS$ ($T\mapsto -T$) gives the two-sided bound since $|g|=\sqrt p$.
(b) A clique (independent set) $S$ has $A_S=\pm(J-I)$, $T=\pm k(k-1)$.
(c) For $H\le Q$ and $x\in H$: $(A_H\psi)(x)=\sum_{h\in H}\chi(x-xh)\psi(xh)=\chi(x)\psi(x)\sum_h\chi(1-h)\psi(h)$ with $\chi(x)=1$,
so the characters of $H$ diagonalize $A_H$. On $\mathbb F_p^*$, $\mathbf 1_H=\frac1m\sum_{\zeta|_H=1}\zeta$; fixing an extension $\eta_0$ of $\psi$,
$\sum_{h\in H}\chi(1-h)\psi(h)=\sum_{x\ne0}\chi(1-x)\eta_0(x)\frac1m\sum_{\zeta}\zeta(x)=\frac1m\sum_{\eta|_H=\psi}J(\chi,\eta)$.
$|J(\chi,\eta)|=\sqrt p$ for $\eta\notin\{1,\chi\}$ (standard); $J(\chi,1)=\sum_{x\ne0}\chi(1-x)=-1$; $J(\chi,\chi)=\sum_x\chi(x-x^2)=-\chi(-1)=-1$. $\square$

**Calibration consequences (interpretation).**
* (a): FR-03 requires a *uniform constant-factor improvement of the Lindsey bound* $\sqrt{p|A||B|}$ for all sets with
  $|A|+|B|\le cp^{1/2+\varepsilon}$ at scales $|A|,|B|\ge\sqrt p$ (in particular at the critical scale $|A|=|B|\asymp\sqrt p$; for smaller sets the trivial bound $|A||B|$ is already below Lindsey). I found no such general improvement in
  the literature; the constant-factor gains at this scale that I found are for the extreme configuration $A+B\subseteq Q\cup\{0\}$
  (Hanson–Petridis 2021: $|A||B|\le p/2+O(\cdot)$, clique number $\le\sqrt{p/2}+1$).
* (c) with $\psi=1$: FR-03 requires $|\sum_{h\in H}\chi(1-h)|\le(1-\delta)\sqrt p$ for all subgroups $H\le Q$ of order
  $\sqrt p\lesssim d\le cp^{1/2+\varepsilon}$. This is a constant-factor strengthening of Gong's bound ($<\sqrt p$ for all $H$) in the regime of
  Bourgain's problem on character sums over shifted subgroups of size about $\sqrt p$ (as I read Gong 2014, it states that problem as open; I did not re-verify Gong's exact wording).
  So **the subgroup case of FR-03 alone already needs a new character-sum estimate** (cancellation in averages of at least about $\sqrt p$ Jacobi sums over cosets).
* (b) gives only $\omega(G_p)\le\rho\sqrt p+1$: FR-03 does **not** by itself improve the Hanson–Petridis bound unless $\rho<1/\sqrt2$.
  Satake (2024) derives the extractor half-barrier and $\omega=o(\sqrt p)$ from RIP with constant $p^{-\tau}$. That hypothesis is much
  stronger than bounded $\kappa$, so those consequences do **not** follow from FR-03.
* Conversely (known: BDFKK 2011; BFMW 2013 Thm 13), flat bilinear bounds with saving $\theta\le c/\log K$ over Lindsey
  for disjoint $A,B$ of size $\le K$ imply FR-03 at size $K$. So FR-03 sits between "constant-factor" and "$1/\log$-factor"
  improvements of Lindsey's bound at scales $\sqrt p\dots p^{1/2+\varepsilon}$.

## 4. Unconditional family: progression part plus an arbitrary sparse part  (not found in a bounded search; a modest structural extension, exponent unchanged)

**Lemma 4.1 (Weil + completion).** Let $I=\{a+d\ell:0\le\ell<H\}$, $d\ne0$, $H<p$, and $x\ne x'$ in $\mathbb F_p$. Then
$$\Big|\sum_{z\in I}\chi(x-z)\chi(x'-z)\Big|\le W(p):=1+2\sqrt p\,(1+\log p).$$
*Proof.* Put $F(\ell)=\chi\big((x-a-d\ell)(x'-a-d\ell)\big)=\chi\big((\ell-\alpha)(\ell-\beta)\big)$ (as $\chi(d^2)=1$), $\alpha=(x-a)/d\neq\beta=(x'-a)/d$.
For $t\in\mathbb F_p$ let $S(t)=\sum_{\ell\in\mathbb F_p}F(\ell)e_p(t\ell)$. Then $S(0)=-1$: with $u=\ell-\alpha\neq0$,
$\chi(u(u-\gamma))=\chi(u^2)\chi(1-\gamma u^{-1})$, $\gamma=\beta-\alpha\ne0$, and $1-\gamma u^{-1}$ runs over $\mathbb F_p\setminus\{1\}$, so $S(0)=0-\chi(1)$.
For $t\neq0$, Weil's bound for mixed character sums (e.g. Iwaniec–Kowalski, *Analytic Number Theory*, Thm 11.23; Schmidt,
*Equations over finite fields*) for a squarefree quadratic and a linear phase gives $|S(t)|\le(2+1-1)\sqrt p=2\sqrt p$.
With $\widehat{\mathbf 1}(t)=\sum_{0\le m<H}e_p(-tm)$ we have $\mathbf 1_{[0,H)}(\ell)=\frac1p\sum_t\widehat{\mathbf 1}(t)e_p(t\ell)$, so
$\big|\sum_{0\le\ell<H}F(\ell)\big|\le\frac1p\big(H|S(0)|+\sum_{t\ne0}|\widehat{\mathbf 1}(t)||S(t)|\big)\le\frac Hp+\frac{2\sqrt p}p\sum_{t=1}^{p-1}\frac1{\sin(\pi t/p)}$,
using $|\widehat{\mathbf 1}(t)|=|\sin(\pi Ht/p)/\sin(\pi t/p)|$. Since $\sin(\pi s)\ge2s$ on $[0,\frac12]$ and the summands are symmetric under $t\mapsto p-t$,
$\sum_{t=1}^{p-1}\frac1{\sin(\pi t/p)}\le2\sum_{t\le(p-1)/2}\frac p{2t}\le p(1+\log p)$. $\square$

**Lemma 4.2 (cross block).** For $I$ as above and any $T\subseteq\mathbb F_p$, $M=(\chi(x-z))_{x\in T,z\in I}$ satisfies
$\|M\|^2\le H+(|T|-1)W(p)$; the same bound holds for every submatrix of $M$.
*Proof.* $MM^*$ has diagonal entries $\le H$ and off-diagonal entries of modulus $\le W(p)$ (Lemma 4.1); a Hermitian matrix has norm at most
its maximal absolute row sum. Submatrices have smaller norm. $\square$

**Lemma 4.3 (block assembly).** If $S=S_0\sqcup T$ then $\|A_S\|\le\max(\|A_{S_0}\|,\|A_T\|)+\|A_{T,S_0}\|$. If
$S_0\subseteq P_1\cup\dots\cup P_r$ (any progressions, lengths $H_j<p$) then $\|A_{T,S_0}\|^2\le\sum_j\big(H_j+(|T|-1)W(p)\big)$.
*Proof.* Split $A_S$ into its block-diagonal and block-off-diagonal parts; the latter has norm $\|A_{T,S_0}\|$. For the second claim
assign each point of $S_0$ to one $P_j$, so $A_{T,S_0}=[M_1\,\cdots\,M_r]$ with $M_j$ a submatrix of the $T\times P_j$ block, and
$\|[M_1\cdots M_r]\|^2=\|\sum_jM_jM_j^*\|\le\sum_j\|M_j\|^2$. $\square$

**Theorem 4 (new family).** Fix $r\ge1$, $0<\eta<1/16$ and $0<c<1/(2r)$; put $\beta=\sqrt{2rc}<1$. For all sufficiently large
$p\equiv1\pmod4$: let $S_0$ lie in a union of $r$ progressions with a common nonzero step, each of length
$\le p^{9/16-\eta}$, let $T\subseteq\mathbb F_p$ be **arbitrary** with $|T|\le c\sqrt p/(1+\log p)$, and let $S$ be
$S_0\cup T$ with or without $\infty$. Then
$$\|(\Phi_p)_S^*(\Phi_p)_S-I\|\le\beta+o(1),\qquad \kappa_2((\Phi_p)_S)\le\sqrt{\tfrac{1+\beta}{1-\beta}}+o(1),$$
where $o(1)\to0$ as $p\to\infty$ depending only on $(r,\eta,c)$. E.g. $c=1/(32r)$ gives $\beta=1/4$ and $\kappa\le\sqrt{5/3}+o(1)\approx1.291$.

*Proof.* Replace $T$ by $T\setminus S_0$. By the repository's progression theorem (from Heath-Brown–Pierce Thm 1.4 with $r=3$),
$\|A_{S_0}\|\le C_\eta r p^{1/2-\eta/3}=o(\sqrt p)$. Gershgorin: $\|A_T\|\le|T|-1=o(\sqrt p)$. Lemma 4.3 with $H_j\le p^{9/16}$:
$\|A_{T,S_0}\|^2\le r p^{9/16}+r|T|W(p)\le rp^{9/16}+r\frac{c\sqrt p}{1+\log p}\big(1+2\sqrt p(1+\log p)\big)=2rcp+o(p)$.
Hence $\|A_{S_0\cup T}\|\le(\beta+o(1))\sqrt p$; the finite Gram deviation is $\frac gpA_{S_0\cup T}$, of norm $\le\beta+o(1)$; the
$\infty$ column adds at most $\sqrt{|S|/p}=o(1)$ (proof of Theorem 2.2). Finally $\kappa^2\le(1+\Delta)/(1-\Delta)$ when the Gram deviation is $\Delta<1$. $\square$

*What is new.* The repository needs **all** of $S$ inside $O(1)$ progressions. Here an arbitrary set of size up to
$c\sqrt p/\log p$ may be added. Such a set is in general not coverable by boundedly many progressions, and the trivial
(Frobenius) bound on the cross block, $\|A_{T,S_0}\|^2\le|T||S_0|$ with $|S_0|\le rp^{9/16-\eta}$, would only allow $|T|\lesssim\delta^2p^{7/16+\eta}/r$.
The genuine gain is therefore the range $p^{7/16+\eta}\lesssim|T|\lesssim\sqrt p/\log p$, and it is small at realistic $p$: the admissible $|T|<\sqrt p/(2r(1+\log p))$ is below 5 points at $p=10^4$ and below 9 at $p=4\cdot10^4$ ($r=1$). Lemma 4.1 is a standard incomplete-correlation (Pólya–Vinogradov/Weil) bound and the Schur-test combination is natural; the theorem is a modest structural extension.
The support size is still $\asymp p^{9/16-\eta}$, so the exponent ($\varepsilon<1/16$) is **not** improved.

*Remarks.* (i) The same proof works for any $S_0$ inside $r$ progressions (arbitrary steps) for which $\|A_{S_0}\|\le\theta\sqrt p$ is known,
with $\beta$ replaced by $\theta+\sqrt{2rc+\sum_jH_j/p}$.
(ii) For a cross block between an arbitrary $T$ and a multiplicative coset $aH$ of index $m$ the analogue of Lemma 4.1 holds for $x\ne x'$ in $T\setminus\{0\}$ with $W\le 2\sqrt p+1$ (no
logarithm): with $F(z)=\chi(x-z)\chi(x'-z)$, $\sum_{h\in H}F(ah)=\frac1m\sum_{y\ne0}F(ay^m)=\frac1m\big(\sum_{y}\chi((x-ay^m)(x'-ay^m))-\chi(xx')\big)$; for $x,x'\ne0$, $x\ne x'$ the polynomial is squarefree of degree $2m$, so Weil gives $\le\frac1m((2m-1)\sqrt p+1)\le2\sqrt p+1$. (For $x=0$ the polynomial is not squarefree; that single row is handled by the trivial bound.)
But the diagonal block $A_{aH}$ is exactly the open case of Theorem 3(c), so this does not give a theorem.

## 5. Why exponent improvements for progressions are blocked (analysis, not an impossibility claim)

> **Erratum (2026-12-16, Asia/Shanghai).**
> * The conclusion of this section is **withdrawn**: "Improving 9/16 seems to need a better Burgess-type bound for linearly twisted short character sums". The same goes for the remark after Theorem 4 that the exponent (ε < 1/16) "is not improved".
> * 9/16 is optimal only for the route below, which applies Heath-Brown–Pierce to the **primal** symbol. Completing the sum and applying classical Burgess (partial Gaussian sums, Burgess 1988; or HBP Thm 1.4) on the **dual** side handles unions of R common-step progressions of length ≤ p^{3/4−δ}.
> * See results_round4.md, Theorem 9. Two referees verified it independently: review/VERIFY_three_quarters.md and review/REVIEW_round3_search.md.
> * The text below is kept unchanged as the original record.

For one progression, $\|A_P\|\le\sup_\theta\big|\sum_{|h|<H}\chi(c+h)e(h\theta)\big|$, and the repository applies Heath-Brown–Pierce
Thm 1.4: $H^{1-1/r}p^{1/(4(r-1))+\epsilon}$ for $H<p^{1/2+1/(4(r-1))}$. Beating $\sqrt p$ needs
$H<p^{\frac r{r-1}(\frac12-\frac1{4(r-1)})}$: $r=2$: $p^{1/2}$; $r=3$: $p^{9/16}$; $r=4$: $p^{5/9}$; $r\to\infty$: $p^{1/2}$.
So $9/16$ is the best this theorem can give. Two alternatives I checked also fail: (i) Schur bounds on $T_HT_H^*$
with Burgess-type bounds for $\sum\chi(m(m+t))$ would give at best $p^{13/24}<p^{9/16}$; (ii) Burgess moments over the shift give
nothing beyond $\sqrt p$. Improving $9/16$ seems to need a better Burgess-type bound for linearly twisted short character sums
(Burgess's exponent $(r+1)/(4r^2)$ in place of $1/(4(r-1))$ would give $p^{5/8}$). I did not obtain one.
