# FR-03 — round 5: progression pairs with distinct steps, 2026-12-16 (Asia/Shanghai)

*Independent referee review: review/REVIEW_round5.md. The referee found every result correct and requested only wording fixes, which have now been applied.*

**Status: FR-03 remains open. The deterministic distinct-step case (uniform in the offset a and a generic step d) is NOT solved.**
Round 5 proves (i) average/measure statements for distinct-step pairs that reach |S| ≈ p^{2/3−δ}, (ii) a deterministic statement
for low-height step ratios (a direct corollary of Theorem 9), and (iii) precise statements on why the round-4 symbol method, and the
standard complete-moment (Karatsuba/Weil) bounds, cannot handle generic steps. We did **not** find a reduction of the uniform
distinct-step statement to a named open conjecture; §4.4 says exactly what we can and cannot claim.

Notation as in results_round4.md: χ = Legendre symbol mod p, ρ(S) = ‖A_S‖/√p, A_S = (χ(x−y))_{x,y∈S}, ‖·‖ = spectral norm.
Weil's bound used below: if f ∈ F_p[x] has m distinct roots in F̄_p and is not of the form c·g², then |Σ_{x∈F_p} χ(f(x))| ≤ (m−1)√p
(Weil; e.g. Lidl–Niederreiter, *Finite Fields*, Thm 5.41; Iwaniec–Kowalski Thm 11.23). Jacobsthal: Σ_z χ(z(z+h)) = −1 for h ≢ 0
(Lidl–Niederreiter Thm 5.48).

| # | Statement | Type | Lean |
|---|---|---|---|
| Thm 10(a) | Exact identity Σ_{a,d∈F_p} tr((B_{a,d}ᵀB_{a,d})²) = explicit ≤ 2L³p² + L⁴; hence ‖B_{a,d}‖ ≥ λ√p for ≤ 3L³/λ⁴ pairs (a,d) | **proven** (elementary) | ‖B‖⁴ ≤ tr, Markov, and the change-of-variables/factorization identity are formalized; the value −1 of the Jacobsthal sum is cited |
| Thm 10(b) | For **every** step ratio d ≠ 0: Σ_a ‖B_{a,d}‖⁴ ≤ 2L³p + 3L⁴√p | **proven** (Weil) | ‖B‖⁴ ≤ tr and Markov only |
| Thm 10(c) | For **every** offset a: Σ_d ‖B_{a,d}‖⁴ ≤ 2L³p + 3L⁴√p (2L < p) | **proven** (Weil) | same |
| Cor 10.1 | Two APs of length L ≤ p^{2/3−δ} with uniformly random relative offset and step ratio: P(ρ(S) is not small for some S ⊆ P₁∪P₂) ≤ 6p^{−δ} | **proven**, asymptotic (uses Thm 9 for the diagonal blocks) | – |
| Cor 10.2 | Fixed arbitrary steps, L = p^{1/2+ε}, ε < 1/8: all but ≤ 5p^{1/2+4ε+4γ} offsets a give cross-block ≤ p^{1/2−γ} | **proven** | – |
| Cor 10.3 | Deterministic: step ratio d ≡ m/n with |m|, n ≤ H and H·L ≤ p^{3/4−δ} ⇒ ρ → 0 uniformly in the offsets | **proven**, immediate from Thm 9 by dilation | – |
| Prop 11 | Every 1-D symbol majorant (any extension, any representation d ≡ m/n) of the cross block is ≥ √((L−1)·min(L, H(d))/2) | **proven** (method barrier) | – |
| Prop 12 | The complete-moment (Karatsuba/Weil) operator bound for interval × arbitrary set gives o(√p) only for L < p^{1/2} | **proven** (computation; method limitation) | – |
| §4.3 | The Gram/Schur route needs short sums of Kloosterman sums S(1, cb²) of length p^{1/2−ε}, and even with ideal input stops at p^{2/3} | heuristic / route analysis | – |
| §5 | Numerics: generic-d cross blocks behave like random ±1 matrices, ρ_× ≈ 2√(L/p) → 0 | numerics (float, uncertified) | – |
| §6 | Erratum to round3_search/REPORT.md §2 ("9/16 covers different steps" is false) | erratum | – |

---------------------------------------------------------------------------------------------------------------------------

## 1. Setting and reduction

Let P₁ = b₁ + d₁·[0,L) and P₂ = b₂ + d₂·[0,L) with d₁, d₂ ∈ F_p^×, 1 ≤ L < p/2. For x = b₁ + d₁i ∈ P₁, y = b₂ + d₂j ∈ P₂,

  x − y = d₁(a + i − dj),  a := (b₁ − b₂)/d₁,  d := d₂/d₁,

so the cross block (χ(x−y))_{x∈P₁, y∈P₂} equals χ(d₁)·B_{a,d} with **B_{a,d}(i,j) := χ(a + i − dj)**, 0 ≤ i, j < L.
d = 1 is the common-step case (Theorem 9). If (b₁,d₁,b₂,d₂) is uniform on (F_p × F_p^×)², then (a,d) is uniform on F_p × F_p^×
(for fixed (b₁,d₁) the map (b₂,d₂) ↦ (a,d) is a bijection).

**Lemma 1.1 (2×2 blocks).** If S ⊆ P₁ ∪ P₂ and each point of S is assigned to one P_s (S = S₁ ⊔ S₂), then
‖A_S‖ ≤ max(‖A_{S₁}‖, ‖A_{S₂}‖) + ‖B_{a,d}‖.
*Proof.* A_S = diag(A_{S₁}, A_{S₂}) + [[0, C],[Cᵀ, 0]], where C is a submatrix of χ(d₁)B_{a,d}; the second matrix has norm ‖C‖ ≤ ‖B_{a,d}‖. ∎

For L ≤ p^{3/4−δ'} the diagonal blocks are ≤ C p^{1/2−η} log³p by Theorem 9 (R = 1). So everything reduces to ‖B_{a,d}‖.

**Lemma 1.2 (fourth-moment majorant; Lean: `bilin_pow_four_le`).** For every real L×L matrix B and vectors u, v:
(uᵀBv)⁴ ≤ ‖u‖⁴‖v‖⁴·Σ_{j,j'}(Σ_i B_{ij}B_{ij'})². Hence ‖B‖⁴ ≤ T(B) := tr((BᵀB)²).
*Proof.* Cauchy–Schwarz twice: (uᵀBv)² ≤ ‖u‖²·vᵀ(BᵀB)v and (vᵀMv)² ≤ ‖v‖⁴‖M‖_F². ∎

For B = B_{a,d}, multiplicativity of χ (with χ(0) = 0) gives

  T(a,d) = Σ_{0≤i₁,i₂,j₁,j₂<L} χ(ℓ₁ℓ₂ℓ₃ℓ₄),  ℓ₁ = a+i₁−dj₁, ℓ₂ = a+i₂−dj₁, ℓ₃ = a+i₁−dj₂, ℓ₄ = a+i₂−dj₂.   (1.1)

Write h = i₂ − i₁ and g = j₂ − j₁ (integers with |h|, |g| < L < p, so h ≡ 0 ⇔ h = 0, and likewise for g).

## 2. Theorem 10 (averages over the offset and/or the step ratio)

**Theorem 10.** Let p be an odd prime and 1 ≤ L < p/2.

(a) (joint average; exact) Σ_{a∈F_p} Σ_{d∈F_p} T(a,d) = L²(p²−p) + L²(L−1)(p−1)² + L²(L−1)(p²−2p) + L²(L−1)² ≤ 2L³p² + L⁴.

(b) (every step ratio) For every d ∈ F_p^×: Σ_{a∈F_p} T(a,d) ≤ 2L³p + 3L⁴√p.

(c) (every offset) For every a ∈ F_p: Σ_{d∈F_p} T(a,d) ≤ 2L³p + 3L⁴√p.

Consequently, for every λ > 0 (Lemma 1.2 and Markov's inequality; Lean: `card_ge_mul_le`):
* #{(a,d) ∈ F_p × F_p^× : ‖B_{a,d}‖ ≥ λ√p} ≤ (2L³ + L⁴/p²)/λ⁴ ≤ 3L³/λ⁴;
* for every d ≠ 0: #{a : ‖B_{a,d}‖ ≥ λ√p} ≤ (2L³/p + 3L⁴p^{−3/2})/λ⁴;
* for every a: #{d ≠ 0 : ‖B_{a,d}‖ ≥ λ√p} ≤ (2L³/p + 3L⁴p^{−3/2})/λ⁴.

### 2.1 Proof of (a)
Sum (1.1) over (a,d) ∈ F_p² and treat each tuple (i₁,i₂,j₁,j₂) separately.
* g ≠ 0. **Lemma 2.1 (Lean: `joint_fourth_identity`, for any function χ : F → ℤ on a finite field F).**
  Σ_{a,d} χ(ℓ₁)χ(ℓ₂)χ(ℓ₃)χ(ℓ₄) = (Σ_z χ(z)χ(z+h))².
  *Proof.* Substitute x = a + i₁ − dj₁ (a bijection in a for fixed d) and then y = −dg (a bijection in d since g ≠ 0).
  Then ℓ₁ = x, ℓ₂ = x+h, ℓ₃ = x+y, ℓ₄ = x+y+h, and Σ_{x,y} χ(x)χ(x+h)χ(x+y)χ(x+y+h) = Σ_x χ(x)χ(x+h)·Σ_z χ(z)χ(z+h)
  (Lean: `shift_square`). ∎
  For h ≠ 0 the Jacobsthal sum is −1, so the contribution is exactly **1**. For h = 0 it is (Σ_z χ(z)²)² = (p−1)².
* g = 0. Then ℓ₃ = ℓ₁, ℓ₄ = ℓ₂, and the sum counts (a,d) with ℓ₁ℓ₂ ≠ 0: p² − p if h = 0 (one line removed), p² − 2p if h ≠ 0
  (two distinct parallel lines removed).

Counting tuples: (h,g) = (0,0): L²; (0, ≠0): L²(L−1); (≠0, 0): L²(L−1); (≠0, ≠0): L²(L−1)². Summing gives the displayed
formula. Since L² + 2L²(L−1) ≤ 2L³, the total is ≤ 2L³p² + L⁴. ∎
(The formula was checked by brute force for p ∈ {13,17,29,37,41} and 2 ≤ L ≤ 7: round5/check_identity.py, round5/check_identity.log.)

### 2.2 Proof of (b)
Fix d ≠ 0. As a polynomial in a, f(a) = ℓ₁ℓ₂ℓ₃ℓ₄ is monic of degree 4 with roots dj₁−i₁, dj₁−i₂, dj₂−i₁, dj₂−i₂ (roots 1,2,3,4).
f is a constant times a square iff these four roots can be perfectly matched into equal pairs:
* {1,2},{3,4}: i₁ = i₂;
* {1,3},{2,4}: d(j₁−j₂) = 0, i.e. j₁ = j₂;
* {1,4},{2,3}: dj₁−i₁ = dj₂−i₂ and dj₁−i₂ = dj₂−i₁; subtracting gives 2(i₂−i₁) ≡ 0, so i₁ = i₂ (p odd).
So if i₁ ≠ i₂ and j₁ ≠ j₂, Weil gives |Σ_a χ(f(a))| ≤ 3√p. The remaining ≤ 2L³ tuples contribute ≤ p each. ∎

### 2.3 Proof of (c)
Fix a. In the variable d, the factor a+i−dj is the constant a+i if j = 0, and −j(d − (a+i)/j) if j ≠ 0.
If some factor is identically 0 (j = 0 and a+i ≡ 0), the sum over d is 0. Otherwise f is a nonzero constant times Π(d − r) over the
factors with j ≠ 0.
* j₁, j₂ ≠ 0: roots r₁ = (a+i₁)/j₁, r₂ = (a+i₂)/j₁, r₃ = (a+i₁)/j₂, r₄ = (a+i₂)/j₂.
  - {1,2},{3,4} forces i₁ = i₂.
  - {1,3},{2,4}: (a+i₁)(j₂−j₁) ≡ 0 ≡ (a+i₂)(j₂−j₁), so j₁ = j₂, or a+i₁ ≡ a+i₂ ≡ 0, i.e. i₁ = i₂.
  - {1,4},{2,3}: (a+i₁)j₂ ≡ (a+i₂)j₁ and (a+i₂)j₂ ≡ (a+i₁)j₁; subtracting, (i₁−i₂)(j₁+j₂) ≡ 0. Since 0 < j₁+j₂ < 2L < p,
    i₁ = i₂.
* Exactly one of j₁, j₂ is 0: two roots (a+i₁)/j, (a+i₂)/j; a square iff i₁ = i₂.
* j₁ = j₂ = 0: then j₁ = j₂.
So again only tuples with i₁ = i₂ or j₁ = j₂ can be squares, and the rest are ≤ 3√p by Weil. ∎

### 2.4 Consequences for FR-03

**Corollary 10.1 (random relative position, up to p^{2/3−δ}).** Let p ≡ 1 (mod 4). Fix 0 < δ < 2/3 and let L ≤ p^{2/3−δ}. Put λ = p^{−δ/2}.
Then all but at most 3p^{2−δ} pairs (a,d) ∈ F_p × F_p^× satisfy ‖B_{a,d}‖ ≤ p^{1/2−δ/2}. For such a pair, every S ⊆ P₁ ∪ P₂ has
ρ(S) ≤ C p^{−η} log³p + p^{−δ/2}, with η > 0 from Theorem 9 applied with δ₉ = 1/12 (L ≤ p^{2/3} = p^{3/4−1/12}).
With the ∞ column, the Gram deviation is ≤ ρ(S) + √(2L/p) → 0. So **if the two APs are chosen uniformly at random (offsets and steps
independent and uniform), then with probability ≥ 1 − 6p^{−δ}: ρ(S) ≤ C p^{−η} log³p + p^{−δ/2} for all S ⊆ P₁ ∪ P₂ (sizes up to 2p^{2/3−δ}).**
The same holds for R APs with independent uniform parameters (union bound over the R(R−1)/2 pairs, then Lemma 3 of round 4):
probability ≥ 1 − 3R²p^{−δ}, and ρ(S) ≤ R(Cp^{−η}log³p + p^{−δ/2}).
*Proof.* Theorem 10(a) with λ = p^{−δ/2}: (2L³ + L⁴/p²)p^{2δ} ≤ 3p^{2−3δ+2δ}. Divide by |F_p × F_p^×| = p(p−1) ≥ p²/2. Then use
Lemma 1.1 and Theorem 9. ∎

**Corollary 10.2 (arbitrary steps, random offset).** Let p ≡ 1 (mod 4). Let 0 < ε < 1/8, L ≤ p^{1/2+ε}, 0 < γ < 1/8 − ε. For **every** pair of steps
(d₁, d₂), all but at most 5p^{1/2+4ε+4γ} = o(p) offsets a have ‖B_{a,d}‖ ≤ p^{1/2−γ}. Likewise, for every offset a, all but at most
5p^{1/2+4ε+4γ} step ratios d. (Since L ≤ p: 2L³/p + 3L⁴p^{−3/2} ≤ 5p^{1/2+4ε}.)

**Corollary 10.3 (low-height ratios, deterministic and uniform in the offset).** Let p ≡ 1 (mod 4). Suppose d ≡ m/n (mod p) with integers 1 ≤ n ≤ H,
|m| ≤ H, and H·L ≤ p^{3/4−δ}. Then every S ⊆ P₁ ∪ P₂ has ρ(S) ≤ C p^{−η} log³p, uniformly in the offset.
*Proof.* After the affine normalization x ↦ (x − b₁)/d₁ (which multiplies A_S by χ(d₁) and relabels), P₁ = [0,L) and P₂ = −a + d[0,L).
Dilating by n multiplies A_S by χ(n). nP₁ ⊂ {0, …, n(L−1)} and nP₂ = −na + m·[0,L) lie in two intervals of length ≤ HL. Apply
Theorem 9 with R = 2 and step 1. ∎
This covers steps such as (1,2), (2,3), and any ratio of height ≤ p^{3/4−δ}/L. All but O(K²) ratios d have height > K
(there are ≤ (2K+1)² pairs (m,n)), so for L = p^{1/2+ε} this deterministic statement covers only a vanishing proportion of the
ratios d: those with H(d) ≤ p^{1/4−ε−δ}.

### 2.5 What Theorem 10 is and is not
* It is an **average-case** statement: two parameters (a,d) of randomness. It proves nothing for any specific d of large height
  uniformly in a, and nothing for general S.
* Closest known average-case result: Magsino–Mixon–Parshall, *Kesten–McKay law for random subensembles of Paley equiangular tight
  frames* (Constr. Approx. 2021, arXiv:1905.04360), for **iid random column subsets** (|S| bits of randomness). Theorem 10 is a much
  more structured ensemble (only a and d random), proved by an exact fourth-moment identity. We did not find this identity or
  Theorem 10 in the literature (searches listed in §7), but it is elementary and may well be folklore.
* **Limits of the method.** (proven) T(a,d) = ‖BᵀB‖_F² ≥ Σ_j((BᵀB)_{jj})² and (BᵀB)_{jj} = #{i : a+i ≢ dj} ≥ L−1, so
  T(a,d) ≥ L(L−1)² for every (a,d): the fourth-moment majorant ‖B‖ ≤ T^{1/4} never beats ≈ L^{3/4}. It can only show
  ‖B‖ = o(√p) when L = o(p^{2/3}). So Cor 10.1 stops at p^{2/3}. (heuristic/sketch) Higher moments averaged over (a,d) do not help: for the sixth
  moment the generic tuples are no longer exactly factorizable, the trivial Weil bound per tuple is 3p^{3/2}, and the resulting range
  is L < p^{7/12}. (heuristic/sketch) In (b), (c), one-parameter averaging leaves exceptional sets of size ≳ √p, so it cannot give a uniform
  (exceptional-set-free) statement.

## 3. Proposition 11 — why the Toeplitz-symbol method (Theorem 9) cannot handle generic steps

Define the height of d ∈ F_p^×: H(d) := min{max(|m|,|n|) : (m,n) ∈ ℤ² \ {0}, m ≡ dn (mod p)}. By pigeonhole H(d) ≤ ⌊√p⌋ + 1 for
every d (Thue/pigeonhole), and #{d : H(d) ≤ K} ≤ (2K+1)² (a vector with |m|,|n| ≤ K < p and m ≡ dn has n ≠ 0,
and determines d = m/n).

**Generalized Toeplitz bound (proven).** Let m ≡ dn with n ≢ 0 (mod p), φ(i,j) = ni − mj ∈ ℤ, c = na. Then
χ(a + i − dj) = χ(n)χ(c + φ(i,j)). If F(θ) = Σ_k f_k e(kθ) is any trigonometric polynomial with f_{φ(i,j)} = χ(c + φ(i,j)) for all
(i,j) ∈ [0,L)², then |u*B_{a,d}v| ≤ sup_θ|F(θ)|·‖u‖‖v‖.
*Proof.* u*Bv = χ(n)∫₀¹F(θ)·conj(Û(nθ))·V̂(mθ)dθ with Û(θ) = Σ u_i e(iθ), V̂(θ) = Σ v_j e(jθ); by Cauchy–Schwarz and
∫₀¹|Û(nθ)|²dθ = ‖u‖² (θ ↦ nθ preserves Haar measure on ℝ/ℤ for an integer n ≠ 0), |u*Bv| ≤ ‖F‖_∞‖u‖‖v‖. ∎
d = 1 (m = n = 1) is Lemma 1 of Theorem 9; Cor 10.3 is this bound with the natural extension f_k = χ(c+k).

**Proposition 11 (barrier for every symbol majorant).** For every representation m ≡ dn and every admissible F as above,

  sup_θ |F(θ)| ≥ ( L(L−1)·H(d) / (L − 1 + H(d)) )^{1/2} ≥ ( (L−1)·min(L, H(d)) / 2 )^{1/2}.

In particular, if (L−1)·min(L, H(d)) ≥ 2p, every such majorant is ≥ √p, i.e. no better than the trivial bound.
For L = p^{1/2+ε} and p large this happens for every d with H(d) ≥ 3p^{1/2−ε}, i.e. for all but O(p^{1−2ε}) of the p−1 ratios d.
*Proof.* sup|F|² ≥ ∫|F|² = Σ_k|f_k|² ≥ #{k ∈ φ(box) : f_k ≠ 0}. If φ(i,j) = φ(i',j') then n(i−i') = m(j−j'). With g = gcd(m,n) and
(m',n') = (m,n)/g we get (i−i', j−j') = t(m', n') for some t ∈ ℤ. Since n ≢ 0 (mod p), p ∤ g, so g is invertible mod p and
gm' ≡ dgn' gives m' ≡ dn'. Thus (m',n') is a nonzero vector of the lattice defining H(d), and max(|m'|,|n'|) ≥ H(d).
Each fiber of φ on the box therefore has at most ⌊(L−1)/H(d)⌋ + 1 ≤ (L−1+H(d))/H(d) points. At most L box points have
a + i − dj ≡ 0 (one i per j). Hence #{k : f_k ≠ 0} ≥ (L² − L)·H(d)/(L − 1 + H(d)). ∎

So the symbol route covers H(d) ≲ p^{3/4−δ}/L (Cor 10.3) and is provably useless for H(d) ≳ p/L; the band in between is open. If H(d) ≥ c√p
and L ≥ (2/c)√p + 1 it is useless. The 1-D completion + Burgess technique of Theorem 9 therefore has no room for generic d
within the class of 1-D symbol majorants θ ↦ (nθ, mθ).
The 2-D symbol of Proposition 6 (round 3) needs S inside a rank-2 GAP with L₁L₂ ≤ p^{1/2+κ₀}; for a generic pair of APs the
smallest rank-2 GAP containing P₁ ∪ P₂ has ≥ L² ≥ p elements, so TB2 does not apply either.

## 4. Other routes and where they stop

### 4.1 Proposition 12 — complete-moment (Karatsuba/Weil) bounds in operator normalization
**Proposition 12 (proven).** Let I be an interval of length L, S ⊆ F_p arbitrary with |S| = K, r ≥ 1. For all α ∈ ℂ^S, β ∈ ℂ^I:

  |Σ_{s∈S, x∈I} α_s β_x χ(x − s)| ≤ K^{1/2 − 1/(2r)}·( C_r p^{1/(2r)} + (2r)^{1/(2r)} L^{1/2} p^{1/(4r)} )·‖α‖₂‖β‖₂,

where C_r depends only on r.
*Proof.* Hölder in s: |Σ_s α_s W_s| ≤ ‖α‖_{2r/(2r−1)}(Σ_{s∈F_p}|W_s|^{2r})^{1/(2r)}, W_s = Σ_x β_x χ(x−s), and ‖α‖_{2r/(2r−1)} ≤
K^{1/2−1/(2r)}‖α‖₂. Expand the 2r-th moment over all s ∈ F_p. Tuples (x₁,…,x_{2r}) whose multiset has every element with even
multiplicity contribute ≤ p·(pairings)·‖β‖₂^{2r}; all others give a non-square polynomial with ≤ 2r roots, so ≤ 2r√p·|β_{x₁}⋯β_{x_{2r}}|,
summing to ≤ 2r√p‖β‖₁^{2r} ≤ 2r√p L^r‖β‖₂^{2r}. ∎
For K = L = p^{θ}: the bound is o(√p) iff θ(1 − 1/(2r)) + 1/(4r) < 1/2 (second term), i.e. iff **θ < 1/2**, for every r.
So this classical route (the one behind Karatsuba's "max(S,X) ≥ p^{1/2+ε}" range, which is stated for **sup-norm** weights; see
Shkredov–Shparlinski, arXiv:1803.08699, §1.1) is useless in the ℓ²-operator normalization FR-03 needs, and it does not use the
structure of S at all. The same applies with the roles of the two sets swapped.
*Remark.* When θ < 1/2, the trivial bound ‖A‖ ≤ √(KL) = p^θ is already o(√p). So the complete-moment bound **never beats the
trivial bound** in this normalization.

### 4.2 Sup-norm vs ℓ² weights (why the bilinear literature does not apply directly)
The known nontrivial bilinear bounds for Σ α_sβ_xχ(s+x) with an interval (Karatsuba; Chang; Shkredov–Shparlinski Thm 1.1) assume
|α_s|, |β_x| ≤ 1 and save against the trivial |S||I|. An operator-norm bound o(√p)‖α‖₂‖β‖₂ at |S| = |I| = p^{1/2+ε} needs, after
dyadic decomposition, |Σ_{x∈X,y∈Y}χ(x−y)| = o(√(p|X||Y|)) for all level sets X ⊆ I, Y ⊆ S. For X = I this follows from Burgess;
the difficulty is sparse arbitrary level sets X ⊂ I, Y ⊂ S with |X||Y| ≈ p, where o(p) is required against the trivial bound |X||Y|. Shkredov–Shparlinski Thm 1.1 requires
X < p^{1/2} (condition (1.8)), so it does not reach |I| = p^{1/2+ε}. Shkredov–Volostnov (arXiv:1606.00358) needs |A+B| ≤ L'|B|
with L' small; for a generic pair of APs |P₁ + P₂| = L², so their bound is trivial here. Bourgain–Garaev–Konyagin–Shparlinski
(sets inside short intervals) is a common-step situation. Alsetri–Shao (arXiv:2509.07765, BLMS 2026) is unweighted Burgess over
rank-2 GAPs. None of these gives the weighted-on-both-sides bound.

### 4.3 The Gram/Schur route (heuristic / route analysis)
‖B‖² = ‖BBᵀ‖ ≤ max_i Σ_{i'}|G(i,i')|, G(i,i+h) = Σ_{j<L} χ((c−dj)(c+h−dj)), c = a+i. Needed: Σ_{|h|<L}|G| = o(p).
* Pólya–Vinogradov for quadratic polynomials gives |G| ≪ √p log p, hence only L ≪ √p/log p.
* Even with square-root cancellation |G| ≈ √L for every h ≠ 0, Σ_h|G| ≈ L^{3/2}, which is o(p) only for L = o(p^{2/3}). So this route
  (like the fourth moment) cannot pass p^{2/3} in principle.
* To go beyond √p one must beat Pólya–Vinogradov for χ(quadratic) on intervals of length ≈ p^{1/2+ε}. After completion, the dual
  coefficients are Kloosterman sums: Σ_x χ(x(x+h))e(bx/p) = e(−hb·2̄/p)·S(1, h²b²·16̄; p) (verified numerically for p ∈ {101,113,197}:
  round5/check_kloost.py). The dual sums have length ≈ p^{1/2−ε} and argument quadratic in b, i.e. sums of Kloosterman sums below the
  Pólya–Vinogradov range. Short-sum bounds for Kloosterman sums of polynomial argument in this range are, to our knowledge, not
  available in the generality needed (Kowalski–Michel–Sawin treat linear arguments in specific ranges; we did not check applicability).
  **Heuristic, not a theorem.** And for d of small height the j-sum is not of this generic type anyway (Cor 10.3 handles those).

### 4.4 Barrier: what the uniform distinct-step statement would imply (honest summary)
Uniform statement U(ε): ‖B_{a,d}‖ = o(√p) uniformly in a ∈ F_p, d ∈ F_p^×, for L = p^{1/2+ε}.
* **Implied (proven, trivial):** taking u = 1_X/√|X|, v = 1_Y/√|Y| — if X ⊆ P₁, Y ⊆ P₂ and X − Y consists of nonzero squares, then
  |X||Y| = o(p). For arbitrary sets the best known bound is Hanson–Petridis, |A||B| ≤ (1/2 + o(1))p. We know no proof of the o(p)
  version even for these structured containers (one interval and one AP of incommensurable step). This is an open-looking
  consequence, but it is not a recognized named conjecture, so we do **not** claim U(ε) is "as hard as" any famous problem.
* **Implied by known conjectures:** the Paley-graph bilinear conjectures of Bandeira–Mixon–Moreira and Satake (which imply FR-03 in
  general) imply U(ε). This is the easy direction and gives no barrier.
* **Not implied (heuristic):** U(ε) does not seem to imply short-character-sum bounds below p^{1/4}: with flat test vectors every bilinear form
  of B reduces to interval sums of length ≥ p^{1/2} or completed sums (§4.2), where Burgess/Lemma 2 of round 4 already work. We tried
  the obvious encodings (Fourier-concentrated u, v; Bohr-set test vectors) and they all produce Bohr sets of size ≈ p/L² < 1.
* **Method barriers (proven):** Prop 11 (every 1-D symbol majorant), Prop 12 (complete-moment bounds), and in §2.5 the bound
  T ≥ L(L−1)² (parameter-averaged fourth moment stops at p^{2/3}).
* **Method barriers (heuristic/sketch):** the §2.5 sixth-moment range L < p^{7/12}, the §2.5 claim that one-parameter averaging
  leaves exceptional sets ≳ √p, and §4.3 (Schur: p^{2/3} even with ideal input).
  What is missing is a genuinely **bilinear estimate with ℓ² weights on both sides** for an interval against an AP of incommensurable
  step, beyond √p. All known bilinear technology for χ(m+n) either needs one side flat (Burgess shifting) or a common lattice
  structure (Toeplitz/symbol), and the generic distinct-step pair has neither.

## 5. Numerics (float; uncertified lower bounds from Lanczos/SVD)

Scripts: round5/cross_numerics.py (`trend`: a ∈ {0, random}; `scan`), round5/trend2.py (a = 0; used to finish p = 10⁶, α = 0.6/0.7 and the
large-n_p primes within the time budget), round5/scan2.py; data round5/cross_trend.jsonl, cross_scan.jsonl, scan2.jsonl.
ρ_× := ‖B_{a,d}‖/√p. Matvecs use FFT convolution on ℤ_p (B v = (χ ⋆ w)(a+i), w = pushforward of v by j ↦ dj). OMP threads ≤ 8.
Random-matrix reference: an L×L ±1 random matrix has norm ≈ 2√L, i.e. ρ_× ≈ 2√(L/p) = 2p^{(α−1)/2}.

| p | α | L | random d (#runs): median ρ_× | random d: max ρ_× (H(d) range) | 2√(L/p) | d=1 (common step) | d=−1 | d=2 | d=1/2 |
|---|---|---|---|---|---|---|---|---|---|
| 100049 | 0.55 | 562 | 0.149 (12) | 0.151 (89–258) | 0.150 | 0.201 | 0.174 | 0.212 | 0.212 |
| 100049 | 0.6 | 1000 | 0.200 (12) | 0.202 (89–258) | 0.200 | 0.259 | 0.259 | 0.319 | 0.319 |
| 100049 | 0.7 | 3163 | 0.358 (12) | 0.362 (89–258) | 0.356 | 0.504 | 0.458 | 0.519 | 0.519 |
| 300017 | 0.55 | 1029 | 0.117 (12) | 0.120 (161–427) | 0.117 | 0.181 | 0.136 | 0.158 | 0.158 |
| 300017 | 0.6 | 1933 | 0.161 (12) | 0.163 (161–427) | 0.161 | 0.252 | 0.195 | 0.218 | 0.218 |
| 300017 | 0.7 | 6823 | 0.302 (12) | 0.308 (161–427) | 0.302 | 0.461 | 0.398 | 0.381 | 0.381 |
| 1000033 | 0.55 | 1995 | 0.089 (12) | 0.090 (202–862) | 0.089 | 0.126 | 0.109 | 0.118 | 0.118 |
| 1000033 | 0.6 | 3981 | 0.126 (7) | 0.127 (202–862) | 0.126 | 0.211 | 0.178 | 0.168 | 0.168 |
| 1000033 | 0.7 | 15849 | 0.255 (3) | 0.257 (70–685) | 0.252 | 0.453 | 0.328 | 0.369 | 0.369 |
| 87481 (n_p=29) | 0.55 | 522 | 0.154 (4) | 0.155 (37–291) | 0.154 | 0.594 | 0.214 | 0.487 | 0.487 |
| 87481 (n_p=29) | 0.6 | 923 | 0.203 (4) | 0.208 (145–221) | 0.205 | 0.733 | 0.228 | 0.613 | 0.613 |
| 87481 (n_p=29) | 0.7 | 2880 | 0.358 (4) | 0.363 (93–246) | 0.363 | 0.950 | 0.415 | 0.855 | 0.855 |
| 515761 (n_p=37) | 0.55 | 1386 | 0.103 (3) | 0.104 (259–619) | 0.104 | 0.512 | 0.183 | 0.423 | 0.423 |
| 515761 (n_p=37) | 0.6 | 2676 | 0.144 (3) | 0.146 (391–704) | 0.144 | 0.656 | 0.201 | 0.549 | 0.549 |
| 515761 (n_p=37) | 0.7 | 9970 | 0.279 (3) | 0.279 (507–641) | 0.278 | 0.927 | 0.373 | 0.815 | 0.815 |

* Scan p = 10009, L = 251 (α = 0.6), 30024 (d, a) pairs: mean ρ_× = 0.310, 99% quantile 0.336, max 0.522; 2√(L/p) = 0.317. Top values (ρ, d, H(d), a): (0.5218, 1, 1, 0), (0.4543, 3639, 11, 5257), (0.4539, 4288, 11, 5378), (0.4518, 6370, 11, 5378), (0.4486, 6370, 11, 0), (0.4486, 5721, 11, 0)
* Scan p = 40009, L = 577 (α = 0.6), 4000 (d, a) pairs: mean ρ_× = 0.238, 99% quantile 0.254, max 0.332; 2√(L/p) = 0.240. Top values (ρ, d, H(d), a): (0.3319, 30008, 5, 0), (0.3176, 5, 5, 0), (0.3139, 25270, 22, 0), (0.313, 14550, 14, 0), (0.3108, 36676, 13, 0), (0.3069, 33341, 6, 0)
* Full scan p = 10009, α = 0.6 (L = 251), all d (a ∈ {0, random} for α=0.6, a=0 for α=0.7), by height: H∈[1–1]: n=2, max 0.522 (d=1), mean 0.435 ; H∈[2–10]: n=124, max 0.425 (d=5005), mean 0.337 ; H∈[11–31]: n=1104, max 0.449 (d=5721), mean 0.313 ; H∈[32–∞]: n=8778, max 0.351 (d=5345), mean 0.312. 2√(L/p) = 0.317. Sup over **all** a for the highest-height d: d=8908 (H=100): max over all a 0.321, mean 0.315 ; d=3303 (H=100): max over all a 0.357, mean 0.345 ; d=6706 (H=100): max over all a 0.357, mean 0.345.

**Reading.**
* For random d (heights 89 … 900, i.e. ≈ √p), ρ_× matches the random-matrix value 2√(L/p) to within ~2% at every (p, α) tested,
  and decays like p^{(α−1)/2}. No sign of ρ_× → 1 or even of growth.
* The largest values come from low-height ratios (d = 1 common step, d = 2, 1/2, −1, and other d with H(d) ≤ 15): exactly the
  ratios covered deterministically by Theorem 9 / Cor 10.3. They also decay with p.
* At the large-n_p primes (87481, n_p = 29; 515761, n_p = 37) the common step and the height-2 ratios are strongly coherent
  (ρ_× = 0.95 for d = 1 and 0.86 for d = 2 at p = 87481, α = 0.7, consistent with round 3/4), but generic d at the same primes is
  again exactly random-matrix-like (0.36 ≈ 2√(L/p)). The biased-prime phenomenon is a low-height phenomenon.
* The fourth-moment majorant (2L³)^{1/4}/√p is far from sharp (it exceeds 1 at α = 0.7); the truth is ≈ 2√L, i.e. "square-root
  cancellation at every level". Theorem 10's range p^{2/3} is a limitation of the method, not of the data.
* These are lower bounds at finite p and say nothing about the limsup; they only indicate that the generic distinct-step case is
  very far from being a counterexample.

## 6. Erratum (dated 2026-12-16) to round3_search/REPORT.md §2
REPORT.md §2 says: "The 9/16 result covers unions of APs with different steps, whose cross blocks are linearly twisted sums
(Heath-Brown–Pierce)." **This is false.** The upstream file frames-and-matrix-designs/FR-03/progression-supports.md (re-read from
raw.githubusercontent.com on 2026-12-16) assumes a **common** step d ≠ 0; its cross blocks are Toeplitz only for that reason. Distinct
steps were never covered upstream. A dated note was added to REPORT.md; the original sentence is kept.

## 7. Novelty searches (2026-12-16)
Web searches (bot web search; titles/abstracts read, not full papers unless noted):
* "bilinear character sum Legendre arithmetic progressions different common differences operator norm" → Shkredov–Shparlinski
  arXiv:1803.08699 (intro and Thm 1.1 read: sup-norm weights, X < p^{1/2}); Shao arXiv:1206.0521; arXiv:2401.07925 (unrelated operator).
* "Karatsuba bilinear character sums both weights intervals" → Karatsuba range via Shkredov–Shparlinski §1.1; trilinear/quadrilinear
  sums (Rev. Mat. Iberoam.).
* "short character sums quadratic polynomial χ(n²+D) Burgess" → Chu arXiv:2609.04092 (abstract): inhomogeneous polynomials, boxes in
  many variables only.
* "Paley ETF random column subsets conditioning" → Magsino–Mixon–Parshall arXiv:1905.04360 (abstract) — iid random subsets only.
* "character sums over GAPs rank 2" → Alsetri–Shao arXiv:2509.07765 (abstract), Chang, Shao.
* "fourth moment Legendre symbol average over shifts and dilations" → arXiv:2203.09448 (moving intervals), arXiv:2604.23661 (large
  sieve for Legendre sums over short intervals) — averages over shifts of a single interval sum, not of bilinear operator norms.
* "Bourgain–Garaev bilinear sumsets Legendre" and "Shkredov–Volostnov additive convolutions" → BGKS (short intervals, flat weights),
  arXiv:1606.00358 (needs small |A+B|/|B|).
Not checked: the 32 forks of OpenProblemsInNLA; full texts of Satake's papers; Kowalski–Michel–Sawin in detail.
Conclusion: we found no prior treatment of distinct-step AP pairs for Paley frames. Theorem 10 is elementary (exact fourth-moment
identity + Weil) and may be folklore; Cor 10.3 is a one-line corollary of Theorem 9.

## 8. Lean (PaleyFrame/Round5.lean, imported by the root PaleyFrame.lean)
Fully proved, no sorry, only the standard axioms (lean/axioms_round5.log):
* `bilin_pow_four_le` — Lemma 1.2: (uᵀBv)⁴ ≤ ‖u‖⁴‖v‖⁴Σ_{j,j'}(Σ_iB_{ij}B_{ij'})² for real rectangular B.
* `card_ge_mul_le` — Markov counting.
* `shift_square` — Σ_xΣ_y g(x)g(x+h)g(x+y)g(x+y+h) = (Σ_z g(z)g(z+h))² on any finite additive group.
* `joint_fourth_identity` — Lemma 2.1 over any finite field, for any χ : F → ℤ.
Not formalized: Weil's bound, the Jacobsthal evaluation −1, the root-matching case analysis of Thm 10(b)(c), and Prop 11/12.
Build tail (lean/build_round5.log):
```
Note: This linter can be disabled with `set_option linter.unusedVariables false`
✔ [7360/7362] Built PaleyFrame.Round5 (5.3s)
✔ [7361/7362] Built PaleyFrame (3.0s)
Build completed successfully (7362 jobs).
'PaleyFrame.Round5.bilin_pow_four_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaleyFrame.Round5.card_ge_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaleyFrame.Round5.shift_square' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaleyFrame.Round5.joint_fourth_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Files
results_round5.md (this file); round5/ (check_identity.py/.log, check_kloost.py, cross_numerics.py, cross_numerics_lib.py, scan2.py,
make_tables.py, *.jsonl, *.log); lean/PaleyFrame/Round5.lean, lean/AxiomCheckRound5.lean, lean/build_round5.log,
lean/axioms_round5.log; erratum note in round3_search/REPORT.md. Nothing pushed.
