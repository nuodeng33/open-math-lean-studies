# FR-03 — round 3 (theory), 2026-12-16 (Asia/Shanghai)

**Status: FR-03 remains open.** Notation: A_S = (χ(x−y))_{x,y∈S}, χ the Legendre symbol, p ≡ 1 (mod 4), e(u) = e^{2πiu}, and
e_p(u) = e(u/p). ‖·‖ is the spectral norm. ρ(S) = ‖A_S‖/√p (by the dilation symmetry this equals max(λ_max, −λ_min)/√p).
The Gram deviation of (Φ_p)_S is ≤ ρ(S) + √(|S|/p) (results.md Thm 2.2), and κ² ≤ (1+Δ)/(1−Δ) whenever the deviation is Δ < 1.

Summary of round 3:
| # | Statement | Type | Lean |
|---|---|---|---|
| Thm 5 | Theorem 4 without the log: the arbitrary part T can have up to τ_r√p points (τ_1 ≈ 0.133) instead of c√p/(1+log p) | **unconditional, new to my knowledge** (bounded search) | linear-algebra core: `PaleyFrame/Round3.lean` |
| Lemma 5.1 | Fejér-majorant correlation bound W* = 4√2·√p·(1+o(1)) (no log) | unconditional (Weil) | analytic input, paper only |
| Prop 6 | Rank-2 reduction: GAP supports ⇔ a 2-D twisted character-sum bound | unconditional reduction | paper |
| Thm 6 | Rank-2 GAPs of size up to p^{1/2+κ₀} satisfy κ → 1, **conditional** on hypothesis TB2 | conditional | paper |
| Prop 7 | Rank-2 GAPs with R ≤ p^{3/8−2ε}H^{−2/3} rows: κ → 1 | unconditional; immediate from the repo's argument made uniform in r | paper |
| Cor 8 | Sets with \|S+S\| < 2.4\|S\| − 3 and 1.4\|S\| ≤ p^{9/16−η}: κ → 1 (with Thm 5: plus τ√p arbitrary points) | unconditional; immediate from Freiman's 2.4 theorem + repo | paper |
| `8 | Subgroups / sumsets / energy dichotomy: what blocks a proof | analysis | – |

---------------------------------------------------------------------------------------------------------------------------

## 5. Theorem 5: progression part plus an arbitrary part of size τ√p (removes the log p of Theorem 4)

**Lemma 5.1 (Fejér-majorant correlation bound).**
* Let p be an odd prime, P = {a + dl : 0 ≤ l < H} with d ≠ 0 and 1 ≤ H ≤ p/3.
* Define ω on ℤ by ω(n) = H^{−1}·#{(u,v) ∈ [0,2H)×[0,H] : u − v = n}.
* Define w on F_p by w(a + dn) = ω(n) for −H ≤ n < 2H, and w(z) = 0 otherwise. This is well defined because n ↦ a + dn is injective on an interval of length 3H ≤ p.

Then:
(i) w ≥ 0, and w ≥ (H+1)/H ≥ 1 on P;
(ii) Σ_z w(z) = 2(H+1);
(iii) for x ≠ x' in F_p,
  |Σ_z w(z)χ(x−z)χ(x'−z)| ≤ W*(H) := 2(H+1)/p + 4√2·√p·√((H+1)/H) + 8(H+1)/√p;
(iv) Σ_z w(z)χ(x−z)² ≤ 2(H+1).

*Proof.*
(i) For 0 ≤ n < H the admissible u are exactly n ≤ u ≤ n + H; all lie in [0,2H), so ω(n) = (H+1)/H. Also ω ≥ 0 everywhere.

(ii) Σ_n ω(n) = (2H)(H+1)/H.

(iv) follows from (ii), since χ² ≤ 1.

(iii) Write ŵ(t) = Σ_z w(z)e_p(−tz). Then ŵ(t) = e_p(−ta)·H^{−1}U(td)·\overline{V(td)}, where U(s) = Σ_{0≤u<2H} e_p(−su) and V(s) = Σ_{0≤v≤H} e_p(−sv).
* The geometric-sum bound |Σ_{n<N} e(nα)| ≤ min(N, 1/(2‖α‖)) (from |sin πα| ≥ 2‖α‖) gives
  |ŵ(t)| ≤ H^{−1} min(2H(H+1), 1/(4‖td/p‖²)).
* As t runs over F_p^×, so does s = td. Hence
  Σ_{t≠0}|ŵ(t)| ≤ (2/H) Σ_{s=1}^{(p−1)/2} min(a, b/s²), with a = 2H(H+1) and b = p²/4.
* Take T₀ = ⌈√(b/a)⌉ ≥ 1. Then Σ_{s≤T₀} a ≤ √(ab) + a and Σ_{s>T₀} b/s² ≤ b/T₀ ≤ √(ab). So
  Σ_{t≠0}|ŵ(t)| ≤ (2/H)(2√(ab) + a) = 2p√(2(H+1)/H) + 4(H+1).

Now expand w(z) = p^{−1}Σ_t ŵ(t)e_p(tz):
  Σ_z w(z)χ((z−x)(z−x')) = p^{−1}Σ_t ŵ(t)·Σ_z χ((z−x)(z−x'))e_p(tz).
* For t = 0 the inner sum is −1 (x ≠ x'), and |ŵ(0)| = 2(H+1).
* For t ≠ 0, Weil's bound for mixed sums (squarefree quadratic, linear phase: (2+1−1)√p; Iwaniec–Kowalski Thm 11.23, exactly as in
  results.md Lemma 4.1) gives |inner| ≤ 2√p.
* Also χ(x−z)χ(x'−z) = χ((z−x)(z−x')).

Hence |·| ≤ 2(H+1)/p + (2√p/p)(2p√(2(H+1)/H) + 4(H+1)) = W*(H). ∎

*Numerical sanity check* (scripts/check_thm5.py → data/check_thm5.log; evidence only). The maximum over 300 random points is far below W*:
| p | H | max sampled correlation | W*(H) | ratio |
|---|---|---|---|---|
| 10009 | 177 | 80.2 | 581.8 | 0.14 |
| 40009 | 387 | 125.1 | 1148.5 | 0.11 |
| 100049 | 649 | 141.8 | 1807.1 | 0.08 |

**Lemma 5.2 (weighted Schur test; Lean: `cross_sq_le_weighted`).**
Hypotheses:
* T, P ⊆ F_p;
* w ≥ 0 on F_p, with w ≥ 1 on P;
* Σ_z w(z)χ(x−z)² ≤ D for x ∈ T;
* |Σ_z w(z)χ(x−z)χ(x'−z)| ≤ W for x ≠ x' in T, with W ≥ 0.

Then for all real h, f:
  (Σ_{x∈T, z∈P} h(x)χ(x−z)f(z))² ≤ (D + (|T|−1)W)·‖h‖²‖f‖².
Equivalently, ‖A_{T,P}‖² ≤ D + (|T|−1)W.

*Proof.*
1. Put u(z) = Σ_{x∈T} h(x)χ(x−z). Cauchy–Schwarz gives (Σ_{z∈P} u f)² ≤ (Σ_P u²)‖f‖².
2. Since w ≥ 1_P and w ≥ 0: Σ_P u² ≤ Σ_z w u² = Σ_{x,x'∈T} h(x)h(x')C(x,x'), where C(x,x') = Σ_z w(z)χ(x−z)χ(x'−z).
3. The diagonal terms contribute ≤ D‖h‖². The off-diagonal terms contribute ≤ W(Σ|h|)² − W‖h‖² ≤ W(|T|−1)‖h‖²,
   by (Σ_T|h|)² ≤ |T|‖h‖². ∎

**Theorem 5.**
Hypotheses:
* p ≡ 1 (mod 4) prime;
* S₀ ⊆ P₁ ∪ … ∪ P_r, where the P_j are arithmetic progressions (arbitrary steps) of lengths 1 ≤ H_j ≤ p/3;
* ‖A_{S₀}‖ ≤ θ₀√p;
* T ⊆ F_p ∖ S₀ arbitrary, with |T| = τ√p.

Then
  ‖A_{S₀∪T}‖ ≤ max(θ₀√p, |T|−1) + (Σ_{j=1}^r [2(H_j+1) + (|T|−1)W*(H_j)])^{1/2}.
Consequently, for S = S₀ ∪ T, with or without ∞, the Gram deviation of (Φ_p)_S is at most
  Δ = max(θ₀, τ) + (Σ_j [2(H_j+1)/p + τ·W*(H_j)/√p])^{1/2} + √(|S|/p)·[∞ ∈ S],
and κ₂((Φ_p)_S) ≤ √((1+Δ)/(1−Δ)) when Δ < 1.

*Proof.*
1. Write A_{S₀∪T} as the 2×2 block matrix with diagonal blocks A_{S₀}, A_T and off-diagonal blocks A_{S₀,T} = A_{T,S₀}ᵀ. Then
   ‖A_{S₀∪T}‖ ≤ max(‖A_{S₀}‖, ‖A_T‖) + ‖A_{T,S₀}‖.
2. ‖A_T‖ ≤ |T| − 1, since every row has |T| − 1 entries ±1 and a zero diagonal.
3. Assign each z ∈ S₀ to one P_j containing it. By results.md Lemma 4.3, ‖A_{T,S₀}‖² ≤ Σ_j ‖A_{T,P_j}‖².
4. Each ‖A_{T,P_j}‖² ≤ 2(H_j+1) + (|T|−1)W*(H_j), by Lemma 5.2 with the weight of Lemma 5.1.
5. The Gram statement follows from results.md Thm 2.2 (the finite Gram deviation is (g/p)A_S; the ∞ column adds ≤ √(|S|/p)). ∎

The finite-column version (with the explicit Θ = max(θ₀, |T|) + √(Σ_j(D_j + |T|W)) and the explicit κ bound) is machine-checked as
`progression_plus_condLE_weighted`. Its hypotheses are: the diagonal bound H0, weights w_j ≥ 1_{P_j}, and HD/HW. HD and HW are Lemma 5.1.

**Corollary 5.3 (with the repository's progression theorem).**
* Fix r ≥ 1 and 0 < η < 1/16. Let S₀ lie in r progressions with a common nonzero step, each of length ≤ p^{9/16−η}, and with all
  H_j ≥ h₀(p) → ∞. (Short progressions can be moved into T.)
* Let T be arbitrary with |T| ≤ τ√p, where τ + 32^{1/4}√(rτ) < 1.

Then for p ≥ p₀(r, η, τ), every S ⊆ S₀ ∪ T ∪ {∞} has κ₂((Φ_p)_S) ≤ √((1+Δ)/(1−Δ)) with Δ = τ + 32^{1/4}√(rτ) + o(1).

*Proof.*
* The repository gives θ₀ = o(1) (its condition numbers tend to 1).
* W*(H_j)/√p = 4√2·√(1+1/H_j) + O((H_j+1)/p) = 4√2 + o(1).
* 2(H_j+1)/p ≤ 2p^{−7/16} and √(|S|/p) ≤ (r p^{9/16} + √p)^{1/2}p^{−1/2} → 0.
* Subsets: ‖A_{S'}‖ ≤ ‖A_S‖ for S' ⊆ S, and the ∞ term only decreases. ∎

*Numbers.* τ_r := the supremum of admissible τ = ((√(√32·r + 4) − 32^{1/4}√r)/2)².
* τ₁ ≈ 0.1329 and τ₂ ≈ 0.0755.
* Theorem 4 allowed |T| < √p/(2r(1+log p)). For r = 1 that is 4.9 points at p = 10⁴ and 33 at p = 10⁶; Theorem 5 allows 13 and 132.
* The exponent is unchanged: |S| ≍ p^{9/16−η}.

*Sharpness of the method (remark, rigorous).* Any version of Theorem 5 allowing arbitrary T with |T| ≥ C√p would in particular
bound ‖A_T‖ ≤ (1−δ)√p for all |T| = C√p. That is FR-03 at the single scale K = C√p, which already requires a uniform constant-factor
improvement of the Lindsey bound at scale √p (results.md Thm 3(a′)) and is open for C ≥ 1. So, up to the value of τ_r, Theorem 5 is the
limit of what any argument treating T as arbitrary can give.

*Numerical check* (check_thm5.py): with S₀ = one interval of length p^{9/16} and T chosen greedily to maximise ‖A_{T,P}‖ (|T| ≈ 0.13√p),
‖A_{T,P}‖²/p = 0.045, 0.025, 0.016 at p = 10009, 40009, 100049. The bound is 2(H+1) + (|T|−1)W*, much larger. No violation.

---------------------------------------------------------------------------------------------------------------------------

## 6. Rank-2 generalised progressions

Setting: P = {a + b m₁ + c m₂ : 0 ≤ b < L₁, 0 ≤ c < L₂}, m₁, m₂ ∈ F_p^×. Its difference GAP is D = {k₁m₁ + k₂m₂ : |k_i| < L_i}.
Call P *2-proper* if the (2L₁−1)(2L₂−1) elements of D are distinct. This implies that P is proper.

**Proposition 6 (exact reduction to a 2-D twisted sum).** Let P be 2-proper, and put
  σ_P(θ) = Σ_{|k₁|<L₁, |k₂|<L₂} χ(k₁m₁ + k₂m₂)·e(k₁θ₁ + k₂θ₂),  θ ∈ ℝ².
Then for every S ⊆ P: ‖A_S‖ ≤ ‖A_P‖ ≤ sup_θ |σ_P(θ)|.

*Proof.*
1. Interlacing gives the first inequality.
2. The map β = (b,c) ↦ a + βm is a bijection from the box B = [0,L₁)×[0,L₂) onto P (2-properness), and
   A_P(β,β') = φ(β−β') with φ(k) = χ(k·m), where k·m = k₁m₁ + k₂m₂.
3. Let N_i ≥ 2L_i and G = ℤ_{N₁}×ℤ_{N₂}. Extend F: B → ℝ by zero to G, and let φ̃ be the function on G equal to φ(k) at the class of each k
   with |k_i| < L_i, and 0 elsewhere. This is well defined because N_i ≥ 2L_i − 1.
4. For β, β' ∈ B the class of β − β' determines β − β', since |β_i − β'_i| < L_i ≤ N_i/2. So
   Σ_{β,β'∈B} F(β)F(β')φ(β−β') = Σ_{β,β'∈G} F(β)F(β')φ̃(β−β') = |G|^{−1} Σ_{ξ∈G} |F̂(ξ)|²·\hat{φ̃}(ξ),
   with \hat{φ̃}(ξ) = Σ_k φ(k)e(−k₁ξ₁/N₁ − k₂ξ₂/N₂) = σ_P(−ξ₁/N₁, −ξ₂/N₂).
5. Parseval (|G|^{−1}Σ|F̂|² = ‖F‖²) gives |Fᵀ A_P F| ≤ max_ξ |σ_P(−ξ/N)|·‖F‖². ∎

So the rank-2 case of FR-03 is *equivalent up to the restriction to grid points* to bounding a two-dimensional character sum over a box,
twisted by an additive character linear in the box coordinates. (The rank-1 case is the same reduction with L₂ = 1. There the twisted 1-D
bound is Heath-Brown–Pierce Thm 1.4, which is what the repository uses.)

**Hypothesis TB2(κ₀, η₀)** (twisted Burgess bound for rank-2 boxes; **open**). There is p₀ such that for all primes p ≥ p₀, all
m₁, m₂ ∈ F_p^× and all L₁, L₂ ≥ 1 with D 2-proper as above and L₁L₂ ≤ p^{1/2+κ₀}:
  sup_{θ∈ℝ²} |Σ_{|k₁|<L₁,|k₂|<L₂} χ(k₁m₁ + k₂m₂) e(k₁θ₁ + k₂θ₂)| ≤ p^{1/2−η₀}.

**Theorem 6 (conditional).** Assume TB2(κ₀, η₀). Then for p ≥ p₀, every S contained in a 2-proper rank-2 GAP P with
L₁L₂ ≤ p^{1/2+κ₀} satisfies ρ(S) ≤ p^{−η₀}. Together with ∞, the Gram deviation is ≤ p^{−η₀} + √(|S|/p) → 0, so κ → 1.
Adding an arbitrary T would need a rank-2 analogue of Lemma 5.1 (a majorant of P with Σ_t|ŵ(t)| = O(p)). For 2-proper GAPs that is
plausible via Bohr-set duality, but I did not prove it, so no combination with T is claimed.

*Proof.* Proposition 6 and TB2 give ‖A_S‖ ≤ p^{1/2−η₀}; then apply results.md Thm 2.2. ∎

*Status of TB2.*
* **Evidence for:** for L₂ = 1 it is HBP-type and true for L₁ ≤ p^{9/16−η}.
* **Untwisted analogue proved:** Alsetri–Shao (arXiv:2509.07765, v2 Jan 2026) prove the untwisted rank-2 analogue: a Burgess bound
  Σ_{n∈A}χ(n) ≪ p^{−δ}|A| for proper rank-2 GAPs with |A| ≥ p^{1/4+ε}. The key input is E_×(A) ≪ (|A|² + |A|⁴/p)log p for every rank-2 GAP.
* **What is missing:** the linear twist e(k·θ). In Burgess' amplification the shift k → k + t·y produces the phase e(t·y·θ), which
  depends on t. That breaks the grouping by u = (k·m)/t on which the multiplicative-energy gain rests. If t is kept separate, the Hölder
  step only reaches Pólya–Vinogradov strength, |D|^{1−1/2r}p^{1/4r} (I checked this computation). Heath-Brown–Pierce overcame this for
  rank 1 at the cost of the exponent (1/(4(r−1)) instead of (r+1)/(4r²)). A rank-2 version would combine their argument with
  Alsetri–Shao's energy bound. **I did not prove this.**
* **Not a duplicate:** rank-2 GAPs with ρ near 1 are being searched for numerically by another agent; I did not run that search.

**Proposition 7 (unconditional; rank-2 GAPs with few rows).**
* Let 0 < ε < 1/16, and let S be contained in R progressions with a common step d, each of length ≤ H ≤ p^{9/16}.
* This includes rank-2 GAPs with L₁ = H, L₂ = R, and also GAPs with R rows that are not 2-proper.

Then ‖A_S‖ ≤ C_ε·R·(2H)^{2/3}·p^{1/8+ε}. Hence ρ(S) → 0 uniformly whenever R·H^{2/3} ≤ p^{3/8−2ε}.

*Proof.*
1. The block of A_S between progressions j and k is χ(d)·(χ(c_{jk} + l − l'))_{l,l'}, a Toeplitz matrix.
2. By the 1-D case of Proposition 6, its norm is ≤ sup_θ |Σ_{|h|<H} χ(c_{jk}+h)e(hθ)|. That is a twisted sum over an interval of length
   2H−1 < p^{1/2+1/8}.
3. Heath-Brown–Pierce Thm 1.4 (moment parameter 3; uniform in the starting point and in the real linear phase; the referee re-checked
   these conditions) bounds it by C_ε(2H)^{2/3}p^{1/8+ε}.
4. An R×R block matrix whose blocks have norm ≤ M has norm ≤ ‖(M)_{R×R}‖ = RM. ∎

*Status.* This is the repository's argument (PR #403) with the dependence on r made explicit. I record it because the repository states
it only for fixed r. It covers rank-2 GAPs whose two side lengths both tend to infinity (for example H = p^{1/2}, R = p^{1/24−2ε},
|S| = p^{13/24−2ε}). These are not coverable by O(1) progressions. **It never exceeds the rank-1 size p^{9/16}**, since
R·H ≤ p^{3/8−2ε}H^{1/3}. No combination with Theorem 5 is claimed: with r = R progressions, Theorem 5's cross term grows like √(Rτ).

---------------------------------------------------------------------------------------------------------------------------

## 7. Sets with small doubling

**Corollary 8 (unconditional).**
* Let 0 < η < 1/16. For p large, let S ⊆ F_p satisfy |S+S| < 2.4|S| − 3 and 1.4|S| ≤ p^{9/16−η}.
* Optionally, let T be arbitrary with |T| ≤ τ√p, τ < τ₁.

Then (Φ_p)_{S∪T∪{∞}} has κ₂ ≤ √((1+Δ)/(1−Δ)) with Δ = τ + 32^{1/4}√τ + o(1). Without T, κ → 1.

*Proof.*
1. Freiman's 2.4-theorem in ℤ/pℤ: if |2S| < 2.4|S| − 3 and |S| < p/35 (p large), then S lies in a progression of at most |2S| − |S| + 1 terms.
   (Stated e.g. in V. Lev's problem page "Small doubling modulo a prime"; Freiman 1961; Rødseth and others for refinements.)
2. Here |2S| − |S| + 1 < 1.4|S| ≤ p^{9/16−η}. So S lies in one progression of admissible length; apply the repository (r = 1), and Cor. 5.3 for T. ∎

*Status.* This is an immediate combination of known theorems; I record it because it is the clean "small doubling" case.
* Doubling between 2.4 and 3: the conjectured 3k−4 theorem in ℤ/pℤ would give the same conclusion. Lev's page says it follows from
  Freiman-type rectification for |S| < cp with a very small c. I did not verify that claim, so I do not use it.
* Doubling K ≥ 3: Freiman/Green–Ruzsa give a dense subset of a GAP of rank d(K). That is rank ≥ 2, so Theorem 6 (conditional) or open.

---------------------------------------------------------------------------------------------------------------------------

## 8. Other families — what I checked and why there is no theorem
* **Multiplicative subgroups/cosets with |H| ≤ p^{1/2+ε}.**
  * The eigenvalues of A_H are λ_ψ = Σ_{h∈H}χ(1−h)ψ(h), ψ ∈ Ĥ (results.md Thm 3(c)).
  * FR-03 on H needs |λ_ψ| ≤ (1−δ)√p for **all** ψ, including twisted ones.
  * Gong (arXiv:1401.4618) proves only < √p, and only for ψ = 1. He states Bourgain's problem (a nontrivial bound at |H| ~ √p) as open.
  * Shkredov–Vyugin (arXiv:1102.1172) bound intersections |R ∩ (R+μ₁) ∩ …|, not character sums.
  * Splitting a twisted sum into cosets of ker ψ loses √(ord ψ).
  * So the subgroup case is genuinely Bourgain's problem plus twists. No theorem.
* **Sumsets A + B.**
  * If S = A + B with |A|, |B| ≥ p^{δ}, the form Σ f(a+b)f(a'+b')χ(…) does not factor.
  * The Karatsuba-type bound for Σ_{a∈A,b∈B} α_a χ(a+b) needs **unweighted** b in an interval. Operator norms need weights on both sides.
  * No theorem.
* **Energy dichotomy.** The low-energy side gets nothing from moments alone (results_round2.md R2.3). The high-energy side reduces via
  Balog–Szemerédi–Gowers and Freiman to dense subsets of GAPs of bounded rank, that is, to Theorem 6 / TB2 (rank 2) or to higher-rank
  analogues. So **TB2 and its rank-d versions are the precise missing inputs for the high-energy half.** The low-energy half needs a
  genuinely bilinear (Bourgain-type) estimate.

## 9. Lean (round 3)
`lean/PaleyFrame/Round3.lean` (new file; reviewed files untouched):
* `cross_sq_le_weighted` — Lemma 5.2.
* `progression_plus_condLE_weighted` — the finite-column assembly of Theorem 5 with explicit Θ and κ. The hypotheses are: H0 (diagonal
  bound on S₀), weights w_j ≥ 0 and ≥ 1 on P_j, D_j ≥ 0, HD (diagonal weighted sums ≤ D_j) and HW (off-diagonal weighted correlations ≤ W).
* **Not formalized:** Lemma 5.1 (Weil and the Fourier decay of w), Corollary 5.3's asymptotics, Propositions 6–7, Theorem 6, Corollary 8.
Build and axiom output: lean/build_round3.log and lean/axioms_round3.log (see lean/ROUND3.md).
