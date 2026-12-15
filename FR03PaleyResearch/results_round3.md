# FR-03 — round 3 (theory), 2026-12-16 (Asia/Shanghai)

**Status: FR-03 remains open.** *Revised 2026-12-16 after the round-3 referee report (review/REVIEW_round3.md, fixes F0–F8). The pre-fix version is kept in review/results_round3_before_fixes.md.*

> **Erratum (2026-12-16, Asia/Shanghai; round 4).**
> * results_round4.md, Theorem 9 (verified by two referees) proves ρ(S) → 0 for S in R common-step progressions of length ≤ p^{3/4−δ}, using completion + classical Burgess on the dual side.
> * The following statements in this file are therefore **withdrawn**:
>   - Cor 5.3, "the exponent is unchanged: |S| ≍ p^{9/16−η}". Cor 5.3 now holds up to p^{3/4−δ} (results_round4.md Cor 9.1).
>   - Prop 7, "never exceeds the rank-1 size p^{9/16}", read as a limit on what is provable. Prop 7 is superseded except in the regime of many short rows.
>   - Cor 8's size limit p^{9/16−η}. It is now 1.4|S| ≤ p^{3/4−δ} (Cor 9.2).
>   - §6 TB2, "κ₀ ≥ 1/16 is stronger than everything known even in rank 1". The rank-1 specialisation is proved for all κ₀ < 1/4; genuine rank-2 TB2 stays open.
> * Short dated notes mark each place. The original sentences are kept.
 Notation: A_S = (χ(x−y))_{x,y∈S}, χ the Legendre symbol, p ≡ 1 (mod 4), e(u) = e^{2πiu}, and
e_p(u) = e(u/p). ‖·‖ is the spectral norm. ρ(S) = ‖A_S‖/√p (by the dilation symmetry this equals max(λ_max, −λ_min)/√p).
The Gram deviation of (Φ_p)_S is ≤ ρ(S) + √(|S|/p) (results.md Thm 2.2), and κ² ≤ (1+Δ)/(1−Δ) whenever the deviation is Δ < 1.

Summary of round 3:
| # | Statement | Type | Lean |
|---|---|---|---|
| Thm 5 | Theorem 4 without the log: asymptotically the arbitrary part T can have up to τ_r√p points (τ₁ ≈ 0.2168, a supremum) instead of c√p/(1+log p) | **unconditional; the statement is new to my knowledge** (bounded search); the log-removal is the standard smoothing device | linear-algebra core: `PaleyFrame/Round3.lean` |
| Lemma 5.1 | Fejér-majorant correlation bound W**(H) = 2√2·√p·√((H+1)/H) + 2(H+1)/p (no log; constant improved by the referee, F0) | unconditional (Weil + smoothing, standard) | analytic input, paper only |
| Prop 6 | Rank-2 reduction (one direction, ⇒): a 2-D twisted character-sum bound implies a bound on ‖A_S‖ for S in the GAP | unconditional sufficient condition | paper |
| Thm 6 | Rank-2 GAPs of size up to p^{1/2+κ₀} satisfy κ → 1, **conditional** on hypothesis TB2 | conditional | paper |
| Prop 7 | Rank-2 GAPs with R ≤ p^{3/8−2ε}H^{−2/3} rows: κ → 1 | unconditional; immediate from the repo's argument made uniform in r | paper |
| Cor 8 | Sets with \|S+S\| < 2.4\|S\| − 3 and 1.4\|S\| ≤ p^{9/16−η}: κ → 1 (with Thm 5: plus τ√p arbitrary points) | unconditional; immediate from Freiman's 2.4 theorem + repo | paper |
| §8 | Subgroups / sumsets / energy dichotomy: what blocks a proof | analysis (the dichotomy part is heuristic) | – |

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
  |Σ_z w(z)χ(x−z)χ(x'−z)| ≤ W**(H) := 2(H+1)/p + 2√2·√p·√((H+1)/H);
(iv) Σ_z w(z)χ(x−z)² ≤ 2(H+1).

*Proof.*
(i) For 0 ≤ n < H the admissible u are exactly n ≤ u ≤ n + H; all lie in [0,2H), so ω(n) = (H+1)/H. Also ω ≥ 0 everywhere.

(ii) Σ_n ω(n) = (2H)(H+1)/H.

(iv) follows from (ii), since χ² ≤ 1.

(iii) Write ŵ(t) = Σ_z w(z)e_p(−tz). Then ŵ(t) = e_p(−ta)·H^{−1}U(td)·\overline{V(td)}, where U(s) = Σ_{0≤u<2H} e_p(−su) and V(s) = Σ_{0≤v≤H} e_p(−sv).
* **L¹ bound (Cauchy–Schwarz + Parseval; this improvement is due to the round-3 referee, F0).** As t runs over F_p, so does s = td. Hence
  Σ_t |ŵ(t)| = H^{−1} Σ_s |U(s)||V(s)| ≤ H^{−1}(Σ_s|U(s)|²)^{1/2}(Σ_s|V(s)|²)^{1/2} = H^{−1}(p·2H)^{1/2}(p(H+1))^{1/2} = p√(2(H+1)/H).
  Here Parseval gives Σ_s|U(s)|² = p·#[0,2H) = 2Hp and Σ_s|V(s)|² = (H+1)p, valid because 2H ≤ p.
  (The first version used the pointwise bound |ŵ(t)| ≤ H^{−1}min(2H(H+1), 1/(4‖td/p‖²)). That gave 2p√(2(H+1)/H) + 4(H+1), twice as large.)

Now expand w(z) = p^{−1}Σ_t ŵ(t)e_p(tz):
  Σ_z w(z)χ((z−x)(z−x')) = p^{−1}Σ_t ŵ(t)·Σ_z χ((z−x)(z−x'))e_p(tz).
* For t = 0 the inner sum is −1 (x ≠ x'), and |ŵ(0)| = 2(H+1).
* For t ≠ 0, Weil's bound for mixed sums (squarefree quadratic, linear phase: (2+1−1)√p; Iwaniec–Kowalski Thm 11.23, exactly as in
  results.md Lemma 4.1) gives |inner| ≤ 2√p.
* Also χ(x−z)χ(x'−z) = χ((z−x)(z−x')).

Hence |·| ≤ 2(H+1)/p + (2√p/p)·Σ_{t≠0}|ŵ(t)| ≤ 2(H+1)/p + 2√p·√(2(H+1)/H) = W**(H). ∎

*Status.* Removing the log from completion by a Fejér-type majorant is the standard smoothing device (smoothed Pólya–Vinogradov). Only its use in Theorem 5 is claimed as new.

*Numerical sanity check* (scripts/check_thm5.py → data/check_thm5.log; evidence only). The FFT value of Σ_t|ŵ(t)| is checked against p√(2(H+1)/H), and the correlation maximum over 300 random points against W**:
| p | H | Σ_t\|ŵ(t)\| (FFT) | p√(2(H+1)/H) | max sampled correlation | W**(H) | ratio |
|---|---|---|---|---|---|---|
| 10009 | 177 | 12788 | 14195 | 80.2 | 283.8 | 0.28 |
| 40009 | 387 | 51021 | 56654 | 125.1 | 566.5 | 0.22 |
| 100049 | 649 | 127503 | 141600 | 141.8 | 895.3 | 0.16 |

The referee's exhaustive check over **all** pairs (review/check_round3.log) gives a true maximum ≈ 1.0–1.1√p, so W** still has slack of about 2.6–2.8.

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
  ‖A_{S₀∪T}‖ ≤ max(θ₀√p, |T|−1) + (Σ_{j=1}^r [2(H_j+1) + (|T|−1)W**(H_j)])^{1/2}.
Consequently, for S = S₀ ∪ T, with or without ∞, the Gram deviation of (Φ_p)_S is at most
  Δ = max(θ₀, τ) + (Σ_j [2(H_j+1)/p + τ·W**(H_j)/√p])^{1/2} + √(|S|/p)·[∞ ∈ S],
and κ₂((Φ_p)_S) ≤ √((1+Δ)/(1−Δ)) when Δ < 1.

*Proof.*
1. Write A_{S₀∪T} as the 2×2 block matrix with diagonal blocks A_{S₀}, A_T and off-diagonal blocks A_{S₀,T} = A_{T,S₀}ᵀ. Then
   ‖A_{S₀∪T}‖ ≤ max(‖A_{S₀}‖, ‖A_T‖) + ‖A_{T,S₀}‖.
2. ‖A_T‖ ≤ |T| − 1, since every row has |T| − 1 entries ±1 and a zero diagonal.
3. Assign each z ∈ S₀ to one P_j containing it. By results.md Lemma 4.3, ‖A_{T,S₀}‖² ≤ Σ_j ‖A_{T,P_j}‖².
4. Each ‖A_{T,P_j}‖² ≤ 2(H_j+1) + (|T|−1)W**(H_j), by Lemma 5.2 with the weight of Lemma 5.1.
5. The Gram statement follows from results.md Thm 2.2 (the finite Gram deviation is (g/p)A_S; the ∞ column adds ≤ √(|S|/p)). ∎

The finite-column version (with the explicit Θ = max(θ₀, |T|) + √(Σ_j(D_j + |T|W)) and the explicit κ bound) is machine-checked as
`progression_plus_condLE_weighted`. Its hypotheses are: the diagonal bound H0, weights w_j ≥ 1_{P_j}, and HD/HW. HD and HW are Lemma 5.1.

**Corollary 5.3 (with the repository's progression theorem).**
* Fix r ≥ 1 and 0 < η < 1/16. Let S₀ lie in r progressions with a common nonzero step, each of length ≤ p^{9/16−η}.
  The P_j only need to *cover* S₀, so each may be padded (same step and start) to length H_j = ⌊p^{9/16−η}⌋. Then H_j → ∞, and no hypothesis on short progressions is needed.
* Let T be arbitrary with |T| ≤ τ√p, where τ + 8^{1/4}√(rτ) < 1.

Then for p ≥ p₀(r, η, τ), every S ⊆ S₀ ∪ T ∪ {∞} has κ₂((Φ_p)_S) ≤ √((1+Δ)/(1−Δ)) with Δ = τ + 8^{1/4}√(rτ) + o(1).
p₀ is **not effective**: the repository's θ₀ = o(1) comes from Heath-Brown–Pierce with an unspecified constant.

*Proof.*
* The repository gives θ₀ = o(1) (its condition numbers tend to 1).
* W**(H_j)/√p = 2√2·√(1+1/H_j) + O(H_j/p^{3/2}) = 2√2 + o(1) (after padding). So the cross term is (rτ·2√2)^{1/2} + o(1) = 8^{1/4}√(rτ) + o(1).
* 2(H_j+1)/p ≤ 2p^{−7/16} and √(|S|/p) ≤ (r p^{9/16} + √p)^{1/2}p^{−1/2} → 0.
* Subsets: ‖A_{S'}‖ ≤ ‖A_S‖ for S' ⊆ S, and the ∞ term only decreases. ∎

*Numbers (asymptotic suprema; read with the caveats below).* τ_r := sup of admissible τ = ((√(√8·r + 4) − 8^{1/4}√r)/2)².
* **τ₁ ≈ 0.2168 and τ₂ ≈ 0.1329** (the first version had 0.1329 and 0.0755, from the weaker W*).
* At τ → τ_r the guaranteed Δ → 1, so κ → ∞. For a usable bound, e.g. κ ≤ 2 (Δ ≤ 0.6), the asymptotic limit is τ ≤ 0.0914 for r = 1.
* For scale only, τ₁√p is 21.7 at p = 10⁴ and 216.8 at p = 10⁶, against Theorem 4's supremum √p/(2(1+ln p)) of 4.9 and 33.7.
  Both are **asymptotic suprema, not guarantees at that p**. Theorem 4's counts carry the same caveat.

*Finite p (F1).*
* **At p ≈ 10⁴ the bound is vacuous.** With H = p^{9/16} ≈ 177 and |T| = 13, even taking θ₀ ≤ τ gives Δ ≈ 0.88. The true interval part has
  θ₀ ≈ 0.42 at p ≈ 10⁴ (numerics.md §4: α = 0.5625, p = 9829). So Δ ≈ 0.42 + 0.75 + 0.14 > 1. At |T| ≈ 21.7 (τ₁) it is vacuous whatever θ₀ is.
* **No rigorous finite-p statement exists**, because θ₀ (the repository's progression bound) has no explicit constant.
  What can be stated is the value of Δ_fin(p, τ) := τ + (2(H+1)/p + (τ√p − 1)·W**(H)/p)^{1/2} + √((H + τ√p + 1)/p), with r = 1 and H = ⌊p^{9/16}⌋.
  That is the full Gram deviation *if* θ₀ ≤ τ:

| τ | first p with Δ_fin < 1 (κ finite) | first p with Δ_fin ≤ 0.6 (κ ≤ 2) | Δ_fin at 10⁴ | at 10⁶ | at 10¹² |
|---|---|---|---|---|---|
| 0.05 | ≈ 10² | ≈ 4.5·10³ | 0.571 | 0.478 | 0.428 |
| 0.10 | ≈ 1.2·10² | never (limit 0.62) | 0.776 | 0.683 | 0.634 |
| 0.15 | ≈ 2.5·10³ | never | 0.947 | 0.853 | 0.804 |
| 0.20 | ≈ 1.5·10⁶ | never | 1.099 | 1.004 | 0.955 |

  A real guarantee also needs θ₀ ≤ τ, i.e. an explicit Heath-Brown–Pierce constant; the numerics suggest θ₀ ≈ 0.2–0.6 at p ≤ 1.2·10⁵.
  The computation is in the round-3 fix log (python snippet; values reproducible from the formula above).
* The exponent is unchanged: |S| ≍ p^{9/16−η}. *[Withdrawn 2026-12-16: with Theorem 9 of results_round4.md as H0, the same statement holds up to p^{3/4−δ}.]*

*Sharpness of the method (remark; the reduction is rigorous, the open status is to my knowledge).* Any version of Theorem 5 allowing
arbitrary T with |T| ≥ C√p would in particular bound ‖A_T‖ ≤ (1−δ)√p for all |T| = C√p (take S₀ = ∅). That is FR-03 at the single scale
K = C√p. For C ≥ 1 it already implies a uniform constant-factor improvement of the Lindsey bound at scale √p (results.md Thm 3(a′)), which
is **open to my knowledge**. So, unless FR-03 at a scale C√p with C ≥ 1 is proved, no argument treating T as arbitrary can go past |T| ≍ √p.
The gap between τ_r and 1 is this method's own loss (the cross term), not a barrier.

*Numerical check* (check_thm5.py, rerun with W**): with S₀ = one interval of length p^{9/16} and T chosen greedily to maximise ‖A_{T,P}‖,
|T| = 21, 43, 68 (≈ τ₁√p): ‖A_{T,P}‖²/p = 0.058, 0.031, 0.019 at p = 10009, 40009, 100049. The bounds 2(H+1) + (|T|−1)W** are
6032, 24569, 61288, i.e. /p = 0.60, 0.61, 0.61. No violation.

---------------------------------------------------------------------------------------------------------------------------

## 6. Rank-2 generalised progressions

Setting: P = {a + b m₁ + c m₂ : 0 ≤ b < L₁, 0 ≤ c < L₂}, m₁, m₂ ∈ F_p^×. Its difference GAP is D = {k₁m₁ + k₂m₂ : |k_i| < L_i}.
Call P *2-proper* if the (2L₁−1)(2L₂−1) elements of D are distinct. Proposition 6 does not need this; it matters only for the plausibility of TB2.

**Proposition 6 (sufficient condition: a 2-D twisted-sum bound ⇒ an operator-norm bound).** Let P be any rank-2 GAP (no properness needed), and put
  σ_P(θ) = Σ_{|k₁|<L₁, |k₂|<L₂} χ(k₁m₁ + k₂m₂)·e(k₁θ₁ + k₂θ₂),  θ ∈ ℝ².
Then for every S ⊆ P: ‖A_S‖ ≤ ‖A_P‖ ≤ sup_θ |σ_P(θ)|.

*Proof.*
1. Interlacing gives the first inequality.
2. The map β = (b,c) ↦ a + β·m sends the box B = [0,L₁)×[0,L₂) onto P. Choose one preimage β(x) ∈ B for each x ∈ P, and let B' ⊆ B be
   the set of chosen preimages. Then A_P(x,y) = M(β(x),β(y)), where M(β,β') = φ(β−β') with φ(k) = χ(k·m) and k·m = k₁m₁ + k₂m₂.
   So A_P is a principal submatrix of M on B × B, and ‖A_P‖ ≤ ‖M‖. It remains to bound |FᵀMF| for F supported on B.
3. Let N_i ≥ 2L_i and G = ℤ_{N₁}×ℤ_{N₂}. Extend F: B → ℝ by zero to G, and let φ̃ be the function on G equal to φ(k) at the class of each k
   with |k_i| < L_i, and 0 elsewhere. This is well defined because N_i ≥ 2L_i − 1.
4. For β, β' ∈ B the class of β − β' determines β − β', since |β_i − β'_i| < L_i ≤ N_i/2. So
   Σ_{β,β'∈B} F(β)F(β')φ(β−β') = Σ_{β,β'∈G} F(β)F(β')φ̃(β−β') = |G|^{−1} Σ_{ξ∈G} |F̂(ξ)|²·\hat{φ̃}(ξ),
   with \hat{φ̃}(ξ) = Σ_k φ(k)e(−k₁ξ₁/N₁ − k₂ξ₂/N₂) = σ_P(−ξ₁/N₁, −ξ₂/N₂).
5. Parseval (|G|^{−1}Σ|F̂|² = ‖F‖²) gives |Fᵀ M F| ≤ max_ξ |σ_P(−ξ/N)|·‖F‖². ∎

So a bound on a two-dimensional character sum over a box, twisted by an additive character linear in the box coordinates, is **sufficient**
for the rank-2 case. Only this direction (⇒) is proved. The converse fails in this form: testing A_P against F = e(β·θ) only controls the
Fejér-weighted sum Σ_k φ(k)(L₁−|k₁|)(L₂−|k₂|)e(k·θ), not the sharp-cutoff σ_P (referee, F4). The rank-1 case is the same one-directional
reduction with L₂ = 1; there the twisted 1-D bound is Heath-Brown–Pierce Thm 1.4, which is what the repository uses.

**Hypothesis TB2(κ₀, η₀)**, with parameters 0 < κ₀ < 1/2 and η₀ > 0 (twisted Burgess bound for rank-2 boxes; **open to my knowledge**). There is p₀ such that for all primes p ≥ p₀, all
m₁, m₂ ∈ F_p^× and all L₁, L₂ ≥ 1 with D 2-proper as above and L₁L₂ ≤ p^{1/2+κ₀}:
  sup_{θ∈ℝ²} |Σ_{|k₁|<L₁,|k₂|<L₂} χ(k₁m₁ + k₂m₂) e(k₁θ₁ + k₂θ₂)| ≤ p^{1/2−η₀}.

**Theorem 6 (conditional).** Assume TB2(κ₀, η₀). Then for p ≥ p₀, every S contained in a 2-proper rank-2 GAP P with
L₁L₂ ≤ p^{1/2+κ₀} satisfies ρ(S) ≤ p^{−η₀}. Together with ∞, the Gram deviation is ≤ p^{−η₀} + √(|S|/p) → 0, so κ → 1.
Adding an arbitrary T would need a rank-2 analogue of Lemma 5.1 (a majorant of P with Σ_t|ŵ(t)| = O(p)). For 2-proper GAPs that is
plausible via Bohr-set duality, but I did not prove it, so no combination with T is claimed.

*Proof.* Proposition 6 and TB2 give ‖A_S‖ ≤ p^{1/2−η₀}; then apply results.md Thm 2.2. ∎

*Status of TB2.*
* **Relation to rank 1:** L₂ = 1 is excluded by nothing, and so is the 2-proper choice m₂ = (2L₁−1)m₁, θ₂ = (2L₁−1)θ₁. In that case σ_P is a
  linearly twisted sum over one interval of length ≈ 4L₁L₂. So **TB2 contains the rank-1 Heath-Brown–Pierce-type statement at length
  p^{1/2+κ₀}**. HBP Thm 1.4 proves that only for κ₀ < 1/16. **TB2 with κ₀ ≥ 1/16 is stronger than everything known even in rank 1** (referee, F5). *[Withdrawn 2026-12-16: completion + Burgess (results_round4.md Lemma 2) proves this rank-1 specialisation for every κ₀ < 1/4. Only genuine rank-2 TB2 remains open to my knowledge.]*
* **Closest literature, and why none of it is TB2:**
  * Kerr, "Some mixed character sums" (arXiv:1410.3587): mixed sums over boxes in F_{q^n}, and with products of linear forms.
  * Pierce, "Burgess bounds for multi-dimensional short mixed character sums" (J. Number Theory 163 (2016); arXiv:1404.6994): one
    character per variable, χ₁(k₁)···χ_d(k_d).
  * Chang: untwisted sums over GAPs of fixed rank for |A| ≥ p^{2/5+ε}, later p^{1/3}.
  * Shao, Bull. LMS 2013 (arXiv:1206.0521): a Pólya–Vinogradov-type bound √p(log p)^r for proper rank-r GAPs. This is also the natural tool for
    the rank-2 analogue of Lemma 5.1 mentioned above.
  * None treats χ of the F_p-valued linear form k₁m₁ + k₂m₂ with a phase linear in (k₁, k₂) at Burgess strength.
* **Untwisted analogue proved:** Alsetri–Shao (arXiv:2509.07765, v2 Jan 2026; Bull. LMS, doi 10.1112/blms.70293) prove the untwisted rank-2 analogue: a Burgess bound
  Σ_{n∈A}χ(n) ≪ p^{−δ}|A| for proper rank-2 GAPs with |A| ≥ p^{1/4+ε}. The key input is E_×(A) ≪ (|A|² + |A|⁴/p)log p for every rank-2 GAP.
* **What is missing:** the linear twist e(k·θ). In Burgess' amplification the shift k → k + t·y produces the phase e(t·y·θ), which
  depends on t. That breaks the grouping by u = (k·m)/t on which the multiplicative-energy gain rests. If t is kept separate, the Hölder
  step only reaches Pólya–Vinogradov strength, |D|^{1−1/2r}p^{1/4r} (my computation; the referee did not re-check it). Heath-Brown–Pierce overcame this for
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
|S| = p^{13/24−2ε}). For generic m₂ these are not coverable by O(1) progressions; for special m₂, e.g. m₂ ≡ (L₁+j)m₁ with small j ≥ 0, the GAP lies in one progression already covered by the repository (F6). **It never exceeds the rank-1 size p^{9/16}** *[2026-12-16: this describes only this method. Theorem 9 (results_round4.md) reaches p^{3/4−δ} for R ≤ p^{η−o(1)} rows.]*, since
R·H ≤ p^{3/8−2ε}H^{1/3}. No combination with Theorem 5 is claimed: with r = R progressions, Theorem 5's cross term grows like √(Rτ).

---------------------------------------------------------------------------------------------------------------------------

## 7. Sets with small doubling

**Corollary 8 (unconditional).**
* Let 0 < η < 1/16. For p large, let S ⊆ F_p satisfy |S+S| < 2.4|S| − 3 and 1.4|S| ≤ p^{9/16−η}.
* Optionally, let T be arbitrary with |T| ≤ τ√p, τ < τ₁.

Then (Φ_p)_{S∪T∪{∞}} has κ₂ ≤ √((1+Δ)/(1−Δ)) with Δ = τ + 8^{1/4}√τ + o(1) (constant updated after F0). Without T, κ → 1.

*Proof.*
1. Freiman's 2.4-theorem in ℤ/pℤ: if |2S| < 2.4|S| − 3 and |S| < p/35 (p large), then S lies in a progression of at most |2S| − |S| + 1 terms.
   (Stated e.g. in V. Lev's problem page "Small doubling modulo a prime"; Freiman 1961; Rødseth and others for refinements.)
2. Here |2S| − |S| + 1 < 1.4|S| ≤ p^{9/16−η}. So S lies in one progression of admissible length; apply the repository (r = 1), and Cor. 5.3 for T. ∎ *[2026-12-16: by Theorem 9 of results_round4.md the size condition relaxes to 1.4|S| ≤ p^{3/4−δ}; see Cor 9.2 there.]*

*Status.* This is an immediate combination of known theorems; I record it because it is the clean "small doubling" case.
* Doubling between 2.4 and 3: the conjectured 3k−4 theorem in ℤ/pℤ would give the same conclusion. Lev's page says it follows from
  Freiman-type rectification for |S| < cp with a very small c. I did not verify that claim, so I do not use it.
* Doubling K ≥ 3: Freiman/Green–Ruzsa give a dense subset of a GAP of rank d(K). That is rank ≥ 2, so Theorem 6 (conditional) or open.

---------------------------------------------------------------------------------------------------------------------------

## 8. Other families — what I checked and why there is no theorem
* **Multiplicative subgroups/cosets with |H| ≤ p^{1/2+ε}.**
  * The eigenvalues of A_H are λ_ψ = Σ_{h∈H}χ(1−h)ψ(h), ψ ∈ Ĥ (results.md Thm 3(c)).
  * FR-03 on H needs |λ_ψ| ≤ (1−δ)√p for **all** ψ, including twisted ones.
  * Gong (arXiv:1401.4618; abstract re-read 2026-12-16) proves max_a |Σ_{x∈H}χ(x+a)| < √p, i.e. the untwisted case ψ = 1; I found no twisted version there. He states Bourgain's problem (a nontrivial bound at |H| ~ √p) as open.
  * Shkredov–Vyugin (arXiv:1102.1172) bound intersections |R ∩ (R+μ₁) ∩ …|, not character sums.
  * Splitting a twisted sum into cosets of ker ψ loses √(ord ψ).
  * So the subgroup case is genuinely Bourgain's problem plus twists. No theorem.
* **Sumsets A + B.**
  * If S = A + B with |A|, |B| ≥ p^{δ}, the form Σ f(a+b)f(a'+b')χ(…) does not factor.
  * The Karatsuba-type bound for Σ_{a∈A,b∈B} α_a χ(a+b) needs **unweighted** b in an interval. Operator norms need weights on both sides.
  * No theorem.
* **Energy dichotomy.** The low-energy side gets nothing from moments alone (results_round2.md R2.3). The high-energy side reduces via
  Balog–Szemerédi–Gowers and Freiman to dense subsets of GAPs of bounded rank, that is, to Theorem 6 / TB2 (rank 2) or to higher-rank
  analogues. **Heuristically**, TB2 and its rank-d versions look like necessary ingredients for the high-energy half. This is not a reduction: BSG/Freiman give a structured subset capturing only part of the energy, and turning that into an operator-norm bound for all of S needs a decomposition with remainder control that I do not provide, possibly with an unbounded number of pieces (F7). The low-energy half needs a
  genuinely bilinear (Bourgain-type) estimate.

## 9. Lean (round 3)
`lean/PaleyFrame/Round3.lean`, now imported by the root `PaleyFrame.lean` together with `PaleyFrame.Equivalence`, so a plain `lake build` checks both:
* `cross_sq_le_weighted` — Lemma 5.2.
* `progression_plus_condLE_weighted` — the finite-column assembly of Theorem 5 with explicit Θ and κ. The hypotheses are: H0 (diagonal
  bound on S₀), weights w_j ≥ 0 and ≥ 1 on P_j, D_j ≥ 0, HD (diagonal weighted sums ≤ D_j) and HW (off-diagonal weighted correlations ≤ W).
* **Not formalized:** Lemma 5.1 (Weil and the Fourier decay of w), Corollary 5.3's asymptotics, Propositions 6–7, Theorem 6, Corollary 8.
No W constant appears in a Lean statement (HW takes a generic W), so F0 needs no Lean change. Build and axiom output: lean/build_round3.log and lean/axioms_round3.log (see lean/ROUND3.md).
