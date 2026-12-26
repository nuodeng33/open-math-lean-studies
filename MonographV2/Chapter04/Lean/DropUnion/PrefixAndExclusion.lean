module

public import PairBReal.Main
public import DropUnion.FrameAndRotation

/-! DROP-FLAG §3 & §6; DROP-B §§1–3; DROP-UNION §1 & §4:
Common fourth-gate prefix `V = ⟨1, X, S, Q, H, T⟩`, reduction `π` on `{6, 5, 3}`,
`3 × 3` multiplication matrix `J_{L'}` with `det J_{L₀} = -D₀` and `J_{L₀} K₀ = (0, 0, -D₀)`,
`17`-element basis of `V²` (`D₀ ≠ 0`), unconditional `6`-row continuous annihilator `upperSixTest`
vanishing on `V²` across `D₀ = 0`, multiplication injectivity on A (`V⁺`), B (`V₈⁺` across `D₀ = 0`),
and the B seam (`v L₀ ∉ V²` with `X³ L₀` degree-`7` witness), plus sequential pivot-collapse
exclusion (`c_i Y_i - M'_i L_i ∈ V_i²` impossibility) and lower-to-higher pivot exclusion. -/
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Filter Topology Set Metric Polynomial
noncomputable section

/-- Common centered fourth-gate prefix parameters `(h, B, χ, d₀, f, t₆, t₅, t₃)`
for histories A, B, C at `(m, n) = (6, 32)` (DROP-FLAG §3, DROP-B §1). -/
structure PrefixParams where
  h : ℝ
  B : ℝ
  chi : ℝ
  d0 : ℝ
  f : ℝ
  t6 : ℝ
  t5 : ℝ
  t3 : ℝ

namespace PrefixParams

def delta (p : PrefixParams) : ℝ := p.d0 - p.h
def eps (p : PrefixParams) : ℝ := p.f - p.B
def g (p : PrefixParams) : ℝ := p.chi + p.h * p.eps + p.B * p.delta

/-- Guard polynomial `D(r, s) = χ - h s - B r + 2 r s` (DROP-FLAG §3 eq. (2)). -/
def D_guard (p : PrefixParams) (r s : ℝ) : ℝ :=
  p.chi - p.h * s - p.B * r + 2 * r * s

/-- Fourth-gate determinant guard `D₀ = D(δ, ε) = χ - h ε - B δ + 2 δ ε` (DROP-B §1). -/
def D0_drop (p : PrefixParams) : ℝ :=
  p.D_guard p.delta p.eps

end PrefixParams

def S_poly : ℝ[X] := X ^ 2
def Q_poly : ℝ[X] := X ^ 4

/-- Normalized octic gate `H = X⁸ + h X⁶ + B X⁵ + χ X³` (DROP-FLAG §3, DROP-B §1). -/
def H_drop (p : PrefixParams) : ℝ[X] :=
  X ^ 8 + C p.h * X ^ 6 + C p.B * X ^ 5 + C p.chi * X ^ 3

/-- Normalized degree-12 gate `T = X¹² + d₀ X¹⁰ + f X⁹ + g X⁷ + t₆ X⁶ + t₅ X⁵ + t₃ X³`. -/
def T_drop (p : PrefixParams) : ℝ[X] :=
  X ^ 12 + C p.d0 * X ^ 10 + C p.f * X ^ 9 + C p.g * X ^ 7 +
    C p.t6 * X ^ 6 + C p.t5 * X ^ 5 + C p.t3 * X ^ 3

/-- Distinguished quartic partner `L₀ = Q + δ S + ε X` (`δ = d₀ - h`, `ε = f - B`). -/
def L0_drop (p : PrefixParams) : ℝ[X] :=
  Q_poly + C p.delta * S_poly + C p.eps * X

/-- Divisor partner quartic `K₀ = Q + (h - δ) S + (B - ε) X` (DROP-B §1 eq. (2)). -/
def K0_drop (p : PrefixParams) : ℝ[X] :=
  Q_poly + C (p.h - p.delta) * S_poly + C (p.B - p.eps) * X

/-- General element `c_Q Q + c_S S + c_X X` of `E_+ = ⟨Q, S, X⟩`. -/
def eplusPoly (cQ cS cX : ℝ) : ℝ[X] :=
  C cQ * Q_poly + C cS * S_poly + C cX * X

/-- Monic quartic `Q + a S + b X` in `1 * Q + ⟨S, X⟩`. -/
def monicQuartic (a b : ℝ) : ℝ[X] :=
  Q_poly + C a * S_poly + C b * X

lemma poly_smul (a : ℝ) (P : ℝ[X]) : a • P = C a * P :=
  Polynomial.smul_eq_C_mul a

private lemma forall_fin3 {P : Fin 3 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i : Fin 3, P i := by
  intro ⟨v, hv⟩; interval_cases v
  · exact h0
  · exact h1
  · exact h2

private lemma forall_fin4 {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i : Fin 4, P i := by
  intro ⟨v, hv⟩; interval_cases v
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma forall_fin5 {P : Fin 5 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) : ∀ i : Fin 5, P i := by
  intro ⟨v, hv⟩; interval_cases v
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

private lemma forall_fin6 {P : Fin 6 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) : ∀ i : Fin 6, P i := by
  intro ⟨v, hv⟩; interval_cases v
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

private lemma forall_fin17 {P : Fin 17 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5)
    (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11)
    (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15) (h16 : P 16) :
    ∀ i : Fin 17, P i := by
  intro ⟨v, hv⟩; interval_cases v
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16

lemma poly_coeff_smul (a : ℝ) (P : ℝ[X]) (k : ℕ) : (a • P).coeff k = a * P.coeff k := by
  rw [poly_smul, Polynomial.coeff_C_mul]

lemma coeff_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hjs ih =>
    rw [Finset.sum_insert hjs, Polynomial.coeff_add, ih, Finset.sum_insert hjs]

/-- Linear projection `Π₃₂ ⊂ ℝ[X] → E32` reading coefficients `0..32`. -/
def polyToE32 : ℝ[X] →ₗ[ℝ] E32 where
  toFun P k := P.coeff k.val
  map_add' P Q := by ext k; exact Polynomial.coeff_add P Q k.val
  map_smul' c P := by ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; exact poly_coeff_smul c P k.val

/-- Structural degree cap `∀ k > d, P.coeff k = 0` avoiding `natDegree = 0` edge splits. -/
def HasCap (d : ℕ) (P : ℝ[X]) : Prop :=
  ∀ k : ℕ, d < k → P.coeff k = 0

lemma hasCap_zero (d : ℕ) : HasCap d 0 :=
  fun _ _ => Polynomial.coeff_zero _

lemma hasCap_C (a : ℝ) : HasCap 0 (C a) := by
  intro k hk
  rw [Polynomial.coeff_C]
  exact ite_eq_right_iff.mpr fun h => absurd h (by omega)

lemma hasCap_one : HasCap 0 (1 : ℝ[X]) := by
  rw [← C_1]
  exact hasCap_C 1

lemma hasCap_X : HasCap 1 (X : ℝ[X]) := by
  intro k hk
  rw [Polynomial.coeff_X]
  exact ite_eq_right_iff.mpr fun h => absurd h (by omega)

lemma hasCap_X_pow (m : ℕ) : HasCap m (X ^ m : ℝ[X]) := by
  intro k hk
  rw [Polynomial.coeff_X_pow]
  exact ite_eq_right_iff.mpr fun h => absurd h (by omega)

lemma hasCap_mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {P : ℝ[X]} (h : HasCap d₁ P) : HasCap d₂ P :=
  fun k hk => h k (lt_of_le_of_lt hd hk)

lemma hasCap_add {d : ℕ} {P Q : ℝ[X]} (hP : HasCap d P) (hQ : HasCap d Q) : HasCap d (P + Q) := by
  intro k hk
  rw [Polynomial.coeff_add, hP k hk, hQ k hk, add_zero]

lemma hasCap_sub {d : ℕ} {P Q : ℝ[X]} (hP : HasCap d P) (hQ : HasCap d Q) : HasCap d (P - Q) := by
  intro k hk
  rw [Polynomial.coeff_sub, hP k hk, hQ k hk, sub_zero]

lemma hasCap_neg {d : ℕ} {P : ℝ[X]} (hP : HasCap d P) : HasCap d (-P) := by
  intro k hk
  rw [Polynomial.coeff_neg, hP k hk, neg_zero]

lemma hasCap_C_mul {d : ℕ} (a : ℝ) {P : ℝ[X]} (hP : HasCap d P) : HasCap d (C a * P) := by
  intro k hk
  rw [Polynomial.coeff_C_mul, hP k hk, mul_zero]

lemma hasCap_smul {d : ℕ} (a : ℝ) {P : ℝ[X]} (hP : HasCap d P) : HasCap d (a • P) := by
  rw [poly_smul]
  exact hasCap_C_mul a hP

lemma hasCap_mul {d₁ d₂ : ℕ} {P Q : ℝ[X]} (hP : HasCap d₁ P) (hQ : HasCap d₂ Q) :
    HasCap (d₁ + d₂) (P * Q) := by
  intro k hk
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  by_cases h1 : d₁ < ij.1
  · rw [hP ij.1 h1, zero_mul]
  · have h2 : d₂ < ij.2 := by omega
    rw [hQ ij.2 h2, mul_zero]

lemma coeff_top_mul {d₁ d₂ : ℕ} {P Q : ℝ[X]} (hP : HasCap d₁ P) (hQ : HasCap d₂ Q) :
    (P * Q).coeff (d₁ + d₂) = P.coeff d₁ * Q.coeff d₂ := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (d₁, d₂)]
  · intro ij hij hne
    rw [Finset.mem_antidiagonal] at hij
    by_cases h1 : d₁ < ij.1
    · rw [hP ij.1 h1, zero_mul]
    · by_cases h2 : d₂ < ij.2
      · rw [hQ ij.2 h2, mul_zero]
      · exfalso
        apply hne
        cases ij
        dsimp at hij h1 h2
        ext <;> omega
  · intro hnot
    exfalso
    exact hnot (Finset.mem_antidiagonal.mpr rfl)

/-- If `P` and `Q` have degree at most `8` and both lack `X⁷`, their product lacks `X¹⁵`
(DROP-B §2 line 111: `YR` has degree at most `16` with zero at `15`). -/
lemma no7_mul_row15 {P Q : ℝ[X]} (hP : HasCap 8 P) (hP7 : P.coeff 7 = 0)
    (hQ : HasCap 8 Q) (hQ7 : Q.coeff 7 = 0) :
    (P * Q).coeff 15 = 0 := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  by_cases h1 : 8 < ij.1
  · rw [hP ij.1 h1, zero_mul]
  · by_cases h2 : 8 < ij.2
    · rw [hQ ij.2 h2, mul_zero]
    · have h7 : ij.1 = 7 ∨ ij.2 = 7 := by omega
      rcases h7 with h71 | h72
      · rw [h71, hP7, zero_mul]
      · rw [h72, hQ7, mul_zero]

lemma hasCap_S : HasCap 2 S_poly := hasCap_X_pow 2
lemma hasCap_Q : HasCap 4 Q_poly := hasCap_X_pow 4

lemma hasCap_eplus (cQ cS cX : ℝ) : HasCap 4 (eplusPoly cQ cS cX) := by
  unfold eplusPoly
  exact hasCap_add
    (hasCap_add (hasCap_C_mul _ hasCap_Q) (hasCap_mono (by decide) (hasCap_C_mul _ hasCap_S)))
    (hasCap_mono (by decide) (hasCap_C_mul _ hasCap_X))

lemma hasCap_monicQuartic (a b : ℝ) : HasCap 4 (monicQuartic a b) := by
  unfold monicQuartic
  exact hasCap_add
    (hasCap_add hasCap_Q (hasCap_mono (by decide) (hasCap_C_mul _ hasCap_S)))
    (hasCap_mono (by decide) (hasCap_C_mul _ hasCap_X))

lemma hasCap_L0 (p : PrefixParams) : HasCap 4 (L0_drop p) :=
  hasCap_monicQuartic p.delta p.eps

lemma hasCap_K0 (p : PrefixParams) : HasCap 4 (K0_drop p) :=
  hasCap_monicQuartic (p.h - p.delta) (p.B - p.eps)

lemma hasCap_H (p : PrefixParams) : HasCap 8 (H_drop p) := by
  unfold H_drop
  exact hasCap_add
    (hasCap_add
      (hasCap_add (hasCap_X_pow 8) (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_X_pow 6))))
      (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_X_pow 5))))
    (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_X_pow 3)))

lemma coeff_H_8 (p : PrefixParams) : (H_drop p).coeff 8 = 1 := by
  unfold H_drop
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  norm_num

lemma coeff_H_7 (p : PrefixParams) : (H_drop p).coeff 7 = 0 := by
  unfold H_drop
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  norm_num

lemma hasCap_T (p : PrefixParams) : HasCap 12 (T_drop p) := by
  unfold T_drop
  exact hasCap_add
    (hasCap_add
      (hasCap_add
        (hasCap_add
          (hasCap_add
            (hasCap_add (hasCap_X_pow 12) (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_X_pow 10))))
            (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_X_pow 9))))
          (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_X_pow 7))))
        (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_X_pow 6))))
      (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_X_pow 5))))
    (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_X_pow 3)))

lemma coeff_T_12 (p : PrefixParams) : (T_drop p).coeff 12 = 1 := by
  unfold T_drop
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  norm_num

lemma coeff_T_11 (p : PrefixParams) : (T_drop p).coeff 11 = 0 := by
  unfold T_drop
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  norm_num

/-- Reduction `π` of polynomials modulo `V₈ = ⟨1, X, S, Q, H⟩` read in rows `(6, 5, 3)`
(DROP-B §1 lines 65–67). -/
def pi8653 (p : PrefixParams) : ℝ[X] →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun P i :=
    let r : ℕ := ![6, 5, 3] i
    P.coeff r - P.coeff 8 * (H_drop p).coeff r
  map_add' P Q := by
    ext i
    simp only [Pi.add_apply, Polynomial.coeff_add]
    ring
  map_smul' c P := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, poly_coeff_smul, RingHom.id_apply]
    ring

lemma pi8653_apply (p : PrefixParams) (P : ℝ[X]) (i : Fin 3) :
    pi8653 p P i = P.coeff (![6, 5, 3] i) - P.coeff 8 * (H_drop p).coeff (![6, 5, 3] i) := rfl

lemma pi8653_H (p : PrefixParams) : pi8653 p (H_drop p) = 0 := by
  ext i
  rw [pi8653_apply, coeff_H_8, one_mul, sub_self, Pi.zero_apply]

lemma pi8653_eplus (p : PrefixParams) (cQ cS cX : ℝ) :
    pi8653 p (eplusPoly cQ cS cX) = 0 := by
  have h8 : (eplusPoly cQ cS cX).coeff 8 = 0 := hasCap_eplus cQ cS cX 8 (by decide)
  ext i
  revert i; refine forall_fin3 ?_ ?_ ?_ <;> (
    rw [pi8653_apply, h8, zero_mul, sub_zero, Pi.zero_apply]
    unfold eplusPoly Q_poly S_poly
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X]
    norm_num)

/-- Exact reconstruction of a degree-`≤ 8` polynomial lacking `X⁷`:
`P = c₈ H + K₀ X⁶ + K₁ X⁵ + K₂ X³ + (low ∈ ⟨1, X, S, Q⟩)`. -/
lemma decomp_deg8_no7 (p : PrefixParams) {P : ℝ[X]} (hcap : HasCap 8 P) (h7 : P.coeff 7 = 0) :
    ∃ (c8 c4 c2 c1 c0 : ℝ),
      P = C c8 * H_drop p +
          C (pi8653 p P 0) * X ^ 6 + C (pi8653 p P 1) * X ^ 5 + C (pi8653 p P 2) * X ^ 3 +
          (C c4 * Q_poly + C c2 * S_poly + C c1 * X + C c0) := by
  let R := P - C (P.coeff 8) * H_drop p
  refine ⟨P.coeff 8, R.coeff 4, R.coeff 2, R.coeff 1, R.coeff 0, ?_⟩
  ext k
  by_cases hk : 8 < k
  · have hP0 := hcap k hk
    have hH0 := hasCap_H p k hk
    have h6 : (X ^ 6 : ℝ[X]).coeff k = 0 := hasCap_X_pow 6 k (by omega)
    have h5 : (X ^ 5 : ℝ[X]).coeff k = 0 := hasCap_X_pow 5 k (by omega)
    have h3 : (X ^ 3 : ℝ[X]).coeff k = 0 := hasCap_X_pow 3 k (by omega)
    have h4 : Q_poly.coeff k = 0 := hasCap_Q k (by omega)
    have h2 : S_poly.coeff k = 0 := hasCap_S k (by omega)
    have h1 : (X : ℝ[X]).coeff k = 0 := hasCap_X k (by omega)
    have hc0 : (C (R.coeff 0)).coeff k = 0 := hasCap_C _ k (by omega)
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, hP0, hH0, h6, h5, h3, h4, h2, h1, hc0, mul_zero, add_zero]
  · have hR_def : R = P - C (P.coeff 8) * H_drop p := rfl
    have hp0 : pi8653 p P 0 = R.coeff 6 := by
      rw [pi8653_apply, hR_def, Polynomial.coeff_sub, Polynomial.coeff_C_mul]; rfl
    have hp1 : pi8653 p P 1 = R.coeff 5 := by
      rw [pi8653_apply, hR_def, Polynomial.coeff_sub, Polynomial.coeff_C_mul]; rfl
    have hp2 : pi8653 p P 2 = R.coeff 3 := by
      rw [pi8653_apply, hR_def, Polynomial.coeff_sub, Polynomial.coeff_C_mul]; rfl
    rw [hp0, hp1, hp2, hR_def]
    unfold Q_poly S_poly H_drop
    have hk_le : k ≤ 8 := Nat.le_of_not_lt hk
    interval_cases k <;> (
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
      try rw [h7]
      norm_num)

/-- The `3 × 3` multiplication matrix `J_{L'}` on `⟨Q, S, X⟩` for `L' = Q + α S + β X`
(DROP-B §1 lines 70–74). -/
def J_mat (p : PrefixParams) (α β : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![α - p.h, 1, 0],
    ![β - p.B, 0, 1],
    ![-p.chi, β, α]]

/-- `π((Q + α S + β X)(c_Q Q + c_S S + c_X X)) = J_{L'} [c_Q, c_S, c_X]ᵀ` (DROP-B §1). -/
theorem pi8653_mul_eplus (p : PrefixParams) (α β cQ cS cX : ℝ) :
    pi8653 p (monicQuartic α β * eplusPoly cQ cS cX) =
      (J_mat p α β).mulVec ![cQ, cS, cX] := by
  have hexp : monicQuartic α β * eplusPoly cQ cS cX =
      C cQ * X ^ 8 + C (α * cQ + cS) * X ^ 6 + C (β * cQ + cX) * X ^ 5 +
      C (α * cS) * X ^ 4 + C (β * cS + α * cX) * X ^ 3 + C (β * cX) * X ^ 2 := by
    unfold monicQuartic eplusPoly Q_poly S_poly
    simp only [map_add, map_mul]
    ring
  rw [hexp]
  ext i; revert i; refine forall_fin3 ?_ ?_ ?_ <;> (
    rw [pi8653_apply]
    simp only [J_mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, H_drop,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    norm_num
    ring)

/-- `det J_{L'} = -D(α, β)` (DROP-B §1 line 76). -/
theorem det_J_mat (p : PrefixParams) (α β : ℝ) :
    (J_mat p α β).det = -p.D_guard α β := by
  unfold J_mat PrefixParams.D_guard
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- `det J_{L₀} = -D₀` (DROP-B §1 line 76 & DROP-UNION §4 line 168). -/
theorem det_J_L0 (p : PrefixParams) :
    (J_mat p p.delta p.eps).det = -p.D0_drop :=
  det_J_mat p p.delta p.eps

/-- `J_{L₀} K₀ = (0, 0, -D₀)` (DROP-B §1 line 83). -/
theorem J_L0_K0 (p : PrefixParams) :
    pi8653 p (L0_drop p * K0_drop p) = ![0, 0, -p.D0_drop] := by
  have hL0 : L0_drop p = monicQuartic p.delta p.eps := rfl
  have hK0 : K0_drop p = eplusPoly 1 (p.h - p.delta) (p.B - p.eps) := by
    unfold K0_drop eplusPoly; simp
  rw [hL0, hK0, pi8653_mul_eplus]
  ext i; revert i; refine forall_fin3 ?_ ?_ ?_ <;> (
    simp only [J_mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      PrefixParams.D0_drop, PrefixParams.D_guard,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring)

/-- `(H + L) L₀ - T` has degree at most `8` and zero coefficient at `X⁷` for every `L ∈ E_+`
(DROP-B §1 line 81). -/
theorem H_add_L_mul_L0_sub_T_cap_no7 (p : PrefixParams) (lQ lS lX : ℝ) :
    let R := (H_drop p + eplusPoly lQ lS lX) * L0_drop p - T_drop p
    HasCap 8 R ∧ R.coeff 7 = 0 := by
  intro R
  have hR_eq : R =
      C (p.h * p.delta + lQ) * X ^ 8 +
      C (p.B * p.eps + lQ * p.delta + lS - p.t6) * X ^ 6 +
      C (p.chi * p.delta + lQ * p.eps + lX - p.t5) * X ^ 5 +
      C (p.chi * p.eps + lS * p.delta) * X ^ 4 +
      C (lS * p.eps + lX * p.delta - p.t3) * X ^ 3 +
      C (lX * p.eps) * X ^ 2 := by
    dsimp [R]
    unfold H_drop T_drop L0_drop eplusPoly Q_poly S_poly
      PrefixParams.g PrefixParams.delta PrefixParams.eps
    simp only [map_add, map_sub, map_mul]
    ring
  rw [hR_eq]
  refine ⟨?_, ?_⟩
  · exact hasCap_add
      (hasCap_add
        (hasCap_add
          (hasCap_add
            (hasCap_add (hasCap_C_mul _ (hasCap_X_pow 8))
              (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_X_pow 6))))
            (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_X_pow 5))))
          (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_X_pow 4))))
        (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_X_pow 3))))
      (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_X_pow 2)))
  · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    norm_num

/-- Residual vector `K = π((H + L) L₀ - T)` of DROP-B §1 eq. (2), varying independently with
`(t₆, t₅, t₃)` via `(-t₆, -t₅, -t₃)`. -/
def K_drop (p : PrefixParams) (L : ℝ[X]) : Fin 3 → ℝ :=
  pi8653 p ((H_drop p + L) * L0_drop p - T_drop p)

/-- DROP-FLAG §3 lines 218–220 & DROP-B §2 lines 138–139:
In `H² - T K₀`, rows `16, 15, 14, 13` vanish, row `12` is `δ²`, and after removing row `12` by `T`,
row `11` is `D₀`. -/
theorem H_sq_sub_T_K0_row11 (p : PrefixParams) :
    let R := H_drop p ^ 2 - T_drop p * K0_drop p - C (p.delta ^ 2) * T_drop p
    HasCap 11 R ∧ R.coeff 11 = p.D0_drop := by
  intro R
  let c10 := p.B ^ 2 - 2 * p.B * p.f - p.d0 ^ 3 + 2 * p.d0 ^ 2 * p.h -
    p.d0 * p.h ^ 2 + p.f ^ 2 - p.t6
  let c9 := p.B * p.d0 ^ 2 - 4 * p.B * p.d0 * p.h + 4 * p.B * p.h ^ 2 +
    p.chi * p.d0 - p.d0 ^ 2 * p.f + 3 * p.d0 * p.f * p.h - 3 * p.f * p.h ^ 2 - p.t5
  let c8 := -2 * p.B ^ 2 * p.d0 + 4 * p.B ^ 2 * p.h + p.B * p.d0 * p.f -
    4 * p.B * p.f * p.h + p.chi * p.f + p.d0 * p.t6 + p.f ^ 2 * p.h - 2 * p.h * p.t6
  let c7 := -p.B * p.d0 ^ 3 + 4 * p.B * p.d0 ^ 2 * p.h - 5 * p.B * p.d0 * p.h ^ 2 +
    2 * p.B * p.h ^ 3 - 2 * p.B * p.t6 - p.chi * p.d0 ^ 2 + 2 * p.chi * p.d0 * p.h -
    p.chi * p.h ^ 2 - p.d0 ^ 2 * p.f * p.h + 2 * p.d0 * p.f * p.h ^ 2 +
    p.d0 * p.t5 - p.f * p.h ^ 3 + p.f * p.t6 - 2 * p.h * p.t5 - p.t3
  let c6 := -2 * p.B * p.t5 + p.chi ^ 2 - p.d0 ^ 2 * p.t6 +
    2 * p.d0 * p.h * p.t6 + p.f * p.t5 - p.h ^ 2 * p.t6
  let c5 := -p.d0 ^ 2 * p.t5 + 2 * p.d0 * p.h * p.t5 +
    p.d0 * p.t3 - p.h ^ 2 * p.t5 - 2 * p.h * p.t3
  let c4 := p.t3 * (p.f - 2 * p.B)
  let c3 := -p.t3 * p.delta ^ 2
  have hR_eq : R =
      C p.D0_drop * X ^ 11 + C c10 * X ^ 10 + C c9 * X ^ 9 + C c8 * X ^ 8 +
      C c7 * X ^ 7 + C c6 * X ^ 6 + C c5 * X ^ 5 + C c4 * X ^ 4 + C c3 * X ^ 3 := by
    dsimp [R, c10, c9, c8, c7, c6, c5, c4, c3]
    unfold H_drop T_drop K0_drop Q_poly S_poly
      PrefixParams.D0_drop PrefixParams.D_guard PrefixParams.g
      PrefixParams.delta PrefixParams.eps
    simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
    ring
  rw [hR_eq]
  refine ⟨?_, ?_⟩
  · repeat (first
      | refine hasCap_add ?_ ?_
      | exact hasCap_C_mul _ (hasCap_X_pow 11)
      | exact hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_X_pow _)))
  · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    norm_num

/-! ### Prefix subspaces `E_+`, `V₈`, `V₈⁺`, `V`, `V⁺`, `V²` and the 17-element basis of `V²` -/

def EPlus_sub : Submodule ℝ ℝ[X] :=
  Submodule.span ℝ ({Q_poly, S_poly, X} : Set ℝ[X])

def v8PlusBasis (p : PrefixParams) : Fin 4 → ℝ[X] :=
  ![X, S_poly, Q_poly, H_drop p]

def v8Basis (p : PrefixParams) : Fin 5 → ℝ[X] :=
  ![1, X, S_poly, Q_poly, H_drop p]

def vPlusBasis (p : PrefixParams) : Fin 5 → ℝ[X] :=
  ![X, S_poly, Q_poly, H_drop p, T_drop p]

def vBasis (p : PrefixParams) : Fin 6 → ℝ[X] :=
  ![1, X, S_poly, Q_poly, H_drop p, T_drop p]

def V8Plus_sub (p : PrefixParams) : Submodule ℝ ℝ[X] :=
  Submodule.span ℝ (Set.range (v8PlusBasis p))

def V8_sub (p : PrefixParams) : Submodule ℝ ℝ[X] :=
  Submodule.span ℝ (Set.range (v8Basis p))

def VPlus_sub (p : PrefixParams) : Submodule ℝ ℝ[X] :=
  Submodule.span ℝ (Set.range (vPlusBasis p))

def V_sub (p : PrefixParams) : Submodule ℝ ℝ[X] :=
  Submodule.span ℝ (Set.range (vBasis p))

/-- The prefix product space `V² = span {u * v | u ∈ V, v ∈ V}`. -/
def V2_sub (p : PrefixParams) : Submodule ℝ ℝ[X] :=
  Submodule.span ℝ {P : ℝ[X] | ∃ u ∈ V_sub p, ∃ v ∈ V_sub p, P = u * v}

/-- The 17 canonical generators of `V²` (`V` together with DROP-FLAG §3 eq. (4) / DROP-B §2 eq. (3)):
`1, X, S, Q, H, T, T², TH, TQ, TS, TX, H², HS, HX, QS, QX, X³`. -/
def v2Basis (p : PrefixParams) : Fin 17 → ℝ[X] :=
  ![1, X, S_poly, Q_poly, H_drop p, T_drop p,
    T_drop p ^ 2, T_drop p * H_drop p, T_drop p * Q_poly, T_drop p * S_poly, T_drop p * X,
    H_drop p ^ 2, H_drop p * S_poly, H_drop p * X, Q_poly * S_poly, Q_poly * X, X ^ 3]

private lemma vb0 (p : PrefixParams) : vBasis p 0 = 1 := rfl
private lemma vb1 (p : PrefixParams) : vBasis p 1 = X := rfl
private lemma vb2 (p : PrefixParams) : vBasis p 2 = S_poly := rfl
private lemma vb3 (p : PrefixParams) : vBasis p 3 = Q_poly := rfl
private lemma vb4 (p : PrefixParams) : vBasis p 4 = H_drop p := rfl
private lemma vb5 (p : PrefixParams) : vBasis p 5 = T_drop p := rfl

private lemma v2b0 (p : PrefixParams) : v2Basis p 0 = 1 := rfl
private lemma v2b1 (p : PrefixParams) : v2Basis p 1 = X := rfl
private lemma v2b2 (p : PrefixParams) : v2Basis p 2 = S_poly := rfl
private lemma v2b3 (p : PrefixParams) : v2Basis p 3 = Q_poly := rfl
private lemma v2b4 (p : PrefixParams) : v2Basis p 4 = H_drop p := rfl
private lemma v2b5 (p : PrefixParams) : v2Basis p 5 = T_drop p := rfl
private lemma v2b6 (p : PrefixParams) : v2Basis p 6 = T_drop p ^ 2 := rfl
private lemma v2b7 (p : PrefixParams) : v2Basis p 7 = T_drop p * H_drop p := rfl
private lemma v2b8 (p : PrefixParams) : v2Basis p 8 = T_drop p * Q_poly := rfl
private lemma v2b9 (p : PrefixParams) : v2Basis p 9 = T_drop p * S_poly := rfl
private lemma v2b10 (p : PrefixParams) : v2Basis p 10 = T_drop p * X := rfl
private lemma v2b11 (p : PrefixParams) : v2Basis p 11 = H_drop p ^ 2 := rfl
private lemma v2b12 (p : PrefixParams) : v2Basis p 12 = H_drop p * S_poly := rfl
private lemma v2b13 (p : PrefixParams) : v2Basis p 13 = H_drop p * X := rfl
private lemma v2b14 (p : PrefixParams) : v2Basis p 14 = Q_poly * S_poly := rfl
private lemma v2b15 (p : PrefixParams) : v2Basis p 15 = Q_poly * X := rfl
private lemma v2b16 (p : PrefixParams) : v2Basis p 16 = X ^ 3 := rfl

lemma mem_EPlus_iff (P : ℝ[X]) :
    P ∈ EPlus_sub ↔ ∃ cQ cS cX : ℝ, P = eplusPoly cQ cS cX := by
  constructor
  · intro hP
    unfold EPlus_sub at hP
    induction hP using Submodule.span_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨1, 0, 0, by unfold eplusPoly; simp⟩
      · exact ⟨0, 1, 0, by unfold eplusPoly; simp⟩
      · exact ⟨0, 0, 1, by unfold eplusPoly; simp⟩
    | zero => exact ⟨0, 0, 0, by unfold eplusPoly; simp⟩
    | add x y _ _ ihx ihy =>
      rcases ihx with ⟨q1, s1, x1, rfl⟩
      rcases ihy with ⟨q2, s2, x2, rfl⟩
      refine ⟨q1 + q2, s1 + s2, x1 + x2, ?_⟩
      unfold eplusPoly; simp only [map_add]; ring
    | smul a x _ ihx =>
      rcases ihx with ⟨q1, s1, x1, rfl⟩
      refine ⟨a * q1, a * s1, a * x1, ?_⟩
      rw [poly_smul]; unfold eplusPoly; simp only [map_mul]; ring
  · rintro ⟨cQ, cS, cX, rfl⟩
    unfold eplusPoly EPlus_sub
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · rw [← poly_smul]
      exact Submodule.smul_mem _ cQ (Submodule.subset_span (by simp))
    · rw [← poly_smul]
      exact Submodule.smul_mem _ cS (Submodule.subset_span (by simp))
    · rw [← poly_smul]
      exact Submodule.smul_mem _ cX (Submodule.subset_span (by simp))

lemma mem_V8Plus_iff (p : PrefixParams) (w : ℝ[X]) :
    w ∈ V8Plus_sub p ↔ ∃ wH wQ wS wX : ℝ, w = C wH * H_drop p + eplusPoly wQ wS wX := by
  constructor
  · intro hw
    unfold V8Plus_sub at hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩
      revert i; refine forall_fin4 ?_ ?_ ?_ ?_
      · exact ⟨0, 0, 0, 1, by dsimp [v8PlusBasis, eplusPoly]; simp⟩
      · exact ⟨0, 0, 1, 0, by dsimp [v8PlusBasis, eplusPoly]; simp⟩
      · exact ⟨0, 1, 0, 0, by dsimp [v8PlusBasis, eplusPoly]; simp⟩
      · exact ⟨1, 0, 0, 0, by dsimp [v8PlusBasis, eplusPoly]; simp⟩
    | zero => exact ⟨0, 0, 0, 0, by unfold eplusPoly; simp⟩
    | add x y _ _ ihx ihy =>
      rcases ihx with ⟨h1, q1, s1, x1, rfl⟩
      rcases ihy with ⟨h2, q2, s2, x2, rfl⟩
      refine ⟨h1 + h2, q1 + q2, s1 + s2, x1 + x2, ?_⟩
      unfold eplusPoly; simp only [map_add]; ring
    | smul a x _ ihx =>
      rcases ihx with ⟨h1, q1, s1, x1, rfl⟩
      refine ⟨a * h1, a * q1, a * s1, a * x1, ?_⟩
      rw [poly_smul]; unfold eplusPoly; simp only [map_mul]; ring
  · rintro ⟨wH, wQ, wS, wX, rfl⟩
    unfold V8Plus_sub eplusPoly
    have hmem : ∀ i : Fin 4, v8PlusBasis p i ∈ Submodule.span ℝ (Set.range (v8PlusBasis p)) :=
      fun i => Submodule.subset_span ⟨i, rfl⟩
    have h0 : C wX * X ∈ Submodule.span ℝ (Set.range (v8PlusBasis p)) := by
      rw [← poly_smul]; exact Submodule.smul_mem _ wX (hmem 0)
    have h1 : C wS * S_poly ∈ Submodule.span ℝ (Set.range (v8PlusBasis p)) := by
      rw [← poly_smul]; exact Submodule.smul_mem _ wS (hmem 1)
    have h2 : C wQ * Q_poly ∈ Submodule.span ℝ (Set.range (v8PlusBasis p)) := by
      rw [← poly_smul]; exact Submodule.smul_mem _ wQ (hmem 2)
    have h3 : C wH * H_drop p ∈ Submodule.span ℝ (Set.range (v8PlusBasis p)) := by
      rw [← poly_smul]; exact Submodule.smul_mem _ wH (hmem 3)
    exact Submodule.add_mem _ h3 (Submodule.add_mem _ (Submodule.add_mem _ h2 h1) h0)

lemma mem_VPlus_iff (p : PrefixParams) (u : ℝ[X]) :
    u ∈ VPlus_sub p ↔ ∃ uT uH uQ uS uX : ℝ,
      u = C uT * T_drop p + C uH * H_drop p + eplusPoly uQ uS uX := by
  constructor
  · intro hu
    unfold VPlus_sub at hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩
      revert i; refine forall_fin5 ?_ ?_ ?_ ?_ ?_
      · exact ⟨0, 0, 0, 0, 1, by dsimp [vPlusBasis, eplusPoly]; simp⟩
      · exact ⟨0, 0, 0, 1, 0, by dsimp [vPlusBasis, eplusPoly]; simp⟩
      · exact ⟨0, 0, 1, 0, by dsimp [vPlusBasis, eplusPoly]; simp⟩
      · exact ⟨0, 1, 0, 0, 0, by dsimp [vPlusBasis, eplusPoly]; simp⟩
      · exact ⟨1, 0, 0, 0, 0, by dsimp [vPlusBasis, eplusPoly]; simp⟩
    | zero => exact ⟨0, 0, 0, 0, 0, by unfold eplusPoly; simp⟩
    | add x y _ _ ihx ihy =>
      rcases ihx with ⟨t1, h1, q1, s1, x1, rfl⟩
      rcases ihy with ⟨t2, h2, q2, s2, x2, rfl⟩
      refine ⟨t1 + t2, h1 + h2, q1 + q2, s1 + s2, x1 + x2, ?_⟩
      unfold eplusPoly; simp only [map_add]; ring
    | smul a x _ ihx =>
      rcases ihx with ⟨t1, h1, q1, s1, x1, rfl⟩
      refine ⟨a * t1, a * h1, a * q1, a * s1, a * x1, ?_⟩
      rw [poly_smul]; unfold eplusPoly; simp only [map_mul]; ring
  · rintro ⟨uT, uH, uQ, uS, uX, rfl⟩
    unfold VPlus_sub eplusPoly
    have hmem : ∀ i : Fin 5, vPlusBasis p i ∈ Submodule.span ℝ (Set.range (vPlusBasis p)) :=
      fun i => Submodule.subset_span ⟨i, rfl⟩
    have h0 : C uX * X ∈ Submodule.span ℝ (Set.range (vPlusBasis p)) := by
      rw [← poly_smul]; exact Submodule.smul_mem _ uX (hmem 0)
    have h1 : C uS * S_poly ∈ Submodule.span ℝ (Set.range (vPlusBasis p)) := by
      rw [← poly_smul]; exact Submodule.smul_mem _ uS (hmem 1)
    have h2 : C uQ * Q_poly ∈ Submodule.span ℝ (Set.range (vPlusBasis p)) := by
      rw [← poly_smul]; exact Submodule.smul_mem _ uQ (hmem 2)
    have h3 : C uH * H_drop p ∈ Submodule.span ℝ (Set.range (vPlusBasis p)) := by
      rw [← poly_smul]; exact Submodule.smul_mem _ uH (hmem 3)
    have h4 : C uT * T_drop p ∈ Submodule.span ℝ (Set.range (vPlusBasis p)) := by
      rw [← poly_smul]; exact Submodule.smul_mem _ uT (hmem 4)
    exact Submodule.add_mem _ (Submodule.add_mem _ h4 h3)
      (Submodule.add_mem _ (Submodule.add_mem _ h2 h1) h0)

private lemma vBasis_mul_mem_span_v2Basis (p : PrefixParams) (i j : Fin 6) :
    vBasis p i * vBasis p j ∈ Submodule.span ℝ (Set.range (v2Basis p)) := by
  let S17 := Submodule.span ℝ (Set.range (v2Basis p))
  have hb : ∀ k : Fin 17, v2Basis p k ∈ S17 := fun k => Submodule.subset_span ⟨k, rfl⟩
  have hQ2 : Q_poly * Q_poly ∈ S17 := by
    have hid : Q_poly * Q_poly =
        (1 : ℝ) • v2Basis p 4 - p.h • v2Basis p 14 - p.B • v2Basis p 15 - p.chi • v2Basis p 16 := by
      rw [v2b4, v2b14, v2b15, v2b16]
      simp only [poly_smul, Q_poly, S_poly, H_drop, map_one]
      ring
    rw [hid]
    exact Submodule.sub_mem _
      (Submodule.sub_mem _
        (Submodule.sub_mem _ (Submodule.smul_mem _ _ (hb 4)) (Submodule.smul_mem _ _ (hb 14)))
        (Submodule.smul_mem _ _ (hb 15)))
      (Submodule.smul_mem _ _ (hb 16))
  have hHQ : H_drop p * Q_poly ∈ S17 := by
    let b6 := p.B * p.eps - p.t6 - p.h ^ 2 * p.delta
    let b5 := p.chi * p.delta - p.t5 - p.B * p.h * p.delta
    let b4 := p.chi * p.eps
    let b3 := -p.t3 - p.chi * p.h * p.delta
    have hid : H_drop p * Q_poly =
        (1 : ℝ) • v2Basis p 5 - p.delta • v2Basis p 12 - p.eps • v2Basis p 13 +
        (p.h * p.delta) • v2Basis p 4 + b6 • v2Basis p 14 + b5 • v2Basis p 15 +
        b4 • v2Basis p 3 + b3 • v2Basis p 16 := by
      rw [v2b5, v2b12, v2b13, v2b4, v2b14, v2b15, v2b3, v2b16]
      dsimp [b6, b5, b4, b3]
      unfold H_drop T_drop Q_poly S_poly PrefixParams.g PrefixParams.delta PrefixParams.eps
      simp only [poly_smul, map_one, map_add, map_sub, map_neg, map_mul, map_pow]
      ring
    rw [hid]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ (hb 5))
          (Submodule.smul_mem _ _ (hb 12))) (Submodule.smul_mem _ _ (hb 13)))
        (Submodule.smul_mem _ _ (hb 4)))
        (Submodule.smul_mem _ _ (hb 14)))
        (Submodule.smul_mem _ _ (hb 15)))
        (Submodule.smul_mem _ _ (hb 3)))
      (Submodule.smul_mem _ _ (hb 16))
  have hXX : (X : ℝ[X]) * X = v2Basis p 2 := by rw [v2b2]; unfold S_poly; ring
  have hXS : (X : ℝ[X]) * S_poly = v2Basis p 16 := by rw [v2b16]; unfold S_poly; ring
  have hSS : S_poly * S_poly = v2Basis p 3 := by rw [v2b3]; unfold S_poly Q_poly; ring
  dsimp only [S17] at hb hQ2 hHQ ⊢
  clear S17
  revert i j
  refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_ <;> refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_
  -- i = 0 (1)
  · rw [vb0, one_mul, ← v2b0 p]; exact hb 0
  · rw [vb0, vb1, one_mul, ← v2b1 p]; exact hb 1
  · rw [vb0, vb2, one_mul, ← v2b2 p]; exact hb 2
  · rw [vb0, vb3, one_mul, ← v2b3 p]; exact hb 3
  · rw [vb0, vb4, one_mul, ← v2b4 p]; exact hb 4
  · rw [vb0, vb5, one_mul, ← v2b5 p]; exact hb 5
  -- i = 1 (X)
  · rw [vb1, vb0, mul_one, ← v2b1 p]; exact hb 1
  · rw [vb1, hXX]; exact hb 2
  · rw [vb1, vb2, hXS]; exact hb 16
  · rw [vb1, vb3, mul_comm, ← v2b15 p]; exact hb 15
  · rw [vb1, vb4, mul_comm, ← v2b13 p]; exact hb 13
  · rw [vb1, vb5, mul_comm, ← v2b10 p]; exact hb 10
  -- i = 2 (S)
  · rw [vb2, vb0, mul_one, ← v2b2 p]; exact hb 2
  · rw [vb2, vb1, mul_comm, hXS]; exact hb 16
  · rw [vb2, hSS]; exact hb 3
  · rw [vb2, vb3, mul_comm, ← v2b14 p]; exact hb 14
  · rw [vb2, vb4, mul_comm, ← v2b12 p]; exact hb 12
  · rw [vb2, vb5, mul_comm, ← v2b9 p]; exact hb 9
  -- i = 3 (Q)
  · rw [vb3, vb0, mul_one, ← v2b3 p]; exact hb 3
  · rw [vb3, vb1, ← v2b15 p]; exact hb 15
  · rw [vb3, vb2, ← v2b14 p]; exact hb 14
  · rw [vb3]; exact hQ2
  · rw [vb3, vb4, mul_comm]; exact hHQ
  · rw [vb3, vb5, mul_comm, ← v2b8 p]; exact hb 8
  -- i = 4 (H)
  · rw [vb4, vb0, mul_one, ← v2b4 p]; exact hb 4
  · rw [vb4, vb1, ← v2b13 p]; exact hb 13
  · rw [vb4, vb2, ← v2b12 p]; exact hb 12
  · rw [vb4, vb3]; exact hHQ
  · rw [vb4, ← sq, ← v2b11 p]; exact hb 11
  · rw [vb4, vb5, mul_comm, ← v2b7 p]; exact hb 7
  -- i = 5 (T)
  · rw [vb5, vb0, mul_one, ← v2b5 p]; exact hb 5
  · rw [vb5, vb1, ← v2b10 p]; exact hb 10
  · rw [vb5, vb2, ← v2b9 p]; exact hb 9
  · rw [vb5, vb3, ← v2b8 p]; exact hb 8
  · rw [vb5, vb4, ← v2b7 p]; exact hb 7
  · rw [vb5, ← sq, ← v2b6 p]; exact hb 6

/-- `V²` is unconditionally spanned by the 17 generators `v2Basis p` (even when `D₀ = 0`). -/
theorem v2_eq_span_v2Basis (p : PrefixParams) :
    V2_sub p = Submodule.span ℝ (Set.range (v2Basis p)) := by
  apply le_antisymm
  · unfold V2_sub
    rw [Submodule.span_le]
    rintro P ⟨u, hu, v, hv, rfl⟩
    unfold V_sub at hu hv
    induction hu using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩
      induction hv using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨j, rfl⟩
        exact vBasis_mul_mem_span_v2Basis p i j
      | zero => simp
      | add y1 y2 _ _ ih1 ih2 =>
        rw [mul_add]; exact Submodule.add_mem _ ih1 ih2
      | smul a y _ ih =>
        rw [mul_smul_comm]; exact Submodule.smul_mem _ a ih
    | zero => simp
    | add x1 x2 _ _ ih1 ih2 =>
      rw [add_mul]; exact Submodule.add_mem _ ih1 ih2
    | smul a x _ ih =>
      rw [smul_mul_assoc]; exact Submodule.smul_mem _ a ih
  · rw [Submodule.span_le]
    rintro P ⟨k, rfl⟩
    have hv : ∀ i : Fin 6, vBasis p i ∈ V_sub p := fun i => Submodule.subset_span ⟨i, rfl⟩
    have hprod : ∀ i j : Fin 6, vBasis p i * vBasis p j ∈ V2_sub p :=
      fun i j => Submodule.subset_span ⟨vBasis p i, hv i, vBasis p j, hv j, rfl⟩
    revert k; refine forall_fin17 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have h := hprod 0 0; rwa [vb0, one_mul, ← v2b0 p] at h
    · have h := hprod 0 1; rwa [vb0, vb1, one_mul, ← v2b1 p] at h
    · have h := hprod 0 2; rwa [vb0, vb2, one_mul, ← v2b2 p] at h
    · have h := hprod 0 3; rwa [vb0, vb3, one_mul, ← v2b3 p] at h
    · have h := hprod 0 4; rwa [vb0, vb4, one_mul, ← v2b4 p] at h
    · have h := hprod 0 5; rwa [vb0, vb5, one_mul, ← v2b5 p] at h
    · have h := hprod 5 5; rwa [vb5, ← sq, ← v2b6 p] at h
    · have h := hprod 5 4; rwa [vb5, vb4, ← v2b7 p] at h
    · have h := hprod 5 3; rwa [vb5, vb3, ← v2b8 p] at h
    · have h := hprod 5 2; rwa [vb5, vb2, ← v2b9 p] at h
    · have h := hprod 5 1; rwa [vb5, vb1, ← v2b10 p] at h
    · have h := hprod 4 4; rwa [vb4, ← sq, ← v2b11 p] at h
    · have h := hprod 4 2; rwa [vb4, vb2, ← v2b12 p] at h
    · have h := hprod 4 1; rwa [vb4, vb1, ← v2b13 p] at h
    · have h := hprod 3 2; rwa [vb3, vb2, ← v2b14 p] at h
    · have h := hprod 3 1; rwa [vb3, vb1, ← v2b15 p] at h
    · have h := hprod 2 1
      have hSX : S_poly * X = X ^ 3 := by unfold S_poly; ring
      rwa [vb2, vb1, hSX, ← v2b16 p] at h

private lemma v2Basis_cap (p : PrefixParams) :
    HasCap 0 (v2Basis p 0) ∧
    HasCap 1 (v2Basis p 1) ∧
    HasCap 2 (v2Basis p 2) ∧
    HasCap 4 (v2Basis p 3) ∧
    HasCap 8 (v2Basis p 4) ∧
    HasCap 12 (v2Basis p 5) ∧
    HasCap 24 (v2Basis p 6) ∧
    HasCap 20 (v2Basis p 7) ∧
    HasCap 16 (v2Basis p 8) ∧
    HasCap 14 (v2Basis p 9) ∧
    HasCap 13 (v2Basis p 10) ∧
    HasCap 16 (v2Basis p 11) ∧
    HasCap 10 (v2Basis p 12) ∧
    HasCap 9 (v2Basis p 13) ∧
    HasCap 6 (v2Basis p 14) ∧
    HasCap 5 (v2Basis p 15) ∧
    HasCap 3 (v2Basis p 16) := by
  refine ⟨hasCap_one, hasCap_X, hasCap_S, hasCap_Q, hasCap_H p, hasCap_T p, ?_,
    hasCap_mul (hasCap_T p) (hasCap_H p),
    hasCap_mul (hasCap_T p) hasCap_Q,
    hasCap_mul (hasCap_T p) hasCap_S,
    hasCap_mul (hasCap_T p) hasCap_X,
    ?_,
    hasCap_mul (hasCap_H p) hasCap_S,
    hasCap_mul (hasCap_H p) hasCap_X,
    hasCap_mul hasCap_Q hasCap_S,
    hasCap_mul hasCap_Q hasCap_X,
    hasCap_X_pow 3⟩
  · rw [v2b6, sq]; exact hasCap_mul (hasCap_T p) (hasCap_T p)
  · rw [v2b11, sq]; exact hasCap_mul (hasCap_H p) (hasCap_H p)

/-- Helper: when `D₀ ≠ 0` and a linear combination `∑ c_i (v2Basis p i)` has zero coefficients at all
rows `> 7`, its upper ten coefficients (`T², TH, TQ, TS, TX, H², T, HS, HX, H`) all vanish. -/
private lemma v2Basis_high_zero_of_above7 (p : PrefixParams) (hD0 : p.D0_drop ≠ 0)
    (c : Fin 17 → ℝ)
    (habove7 : ∀ r : ℕ, 7 < r → (∑ i : Fin 17, c i • v2Basis p i).coeff r = 0) :
    c 6 = 0 ∧ c 7 = 0 ∧ c 8 = 0 ∧ c 9 = 0 ∧ c 10 = 0 ∧ c 11 = 0 ∧
      c 5 = 0 ∧ c 12 = 0 ∧ c 13 = 0 ∧ c 4 = 0 := by
  obtain ⟨h0c, h1c, h2c, h3c, h4c, h5c, h6c, h7c, h8c, h9c, h10c, h11c, h12c, h13c, h14c, h15c, h16c⟩ :=
    v2Basis_cap p
  -- Step 1: row 24 gives c 6 = 0
  have hc6 : c 6 = 0 := by
    have h24 := habove7 24 (by decide)
    rw [coeff_sum_finset, Finset.sum_eq_single (6 : Fin 17)] at h24
    · have htop : (v2Basis p 6).coeff 24 = 1 := by
        rw [v2b6, sq]
        change (T_drop p * T_drop p).coeff (12 + 12) = 1
        rw [coeff_top_mul (hasCap_T p) (hasCap_T p), coeff_T_12]; ring
      rw [poly_coeff_smul, htop, mul_one] at h24
      exact h24
    · intro i hmem hi6; clear hmem
      revert i hi6; refine forall_fin17 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        (intro hi6; rw [poly_coeff_smul])
      · rw [h0c 24 (by decide), mul_zero]
      · rw [h1c 24 (by decide), mul_zero]
      · rw [h2c 24 (by decide), mul_zero]
      · rw [h3c 24 (by decide), mul_zero]
      · rw [h4c 24 (by decide), mul_zero]
      · rw [h5c 24 (by decide), mul_zero]
      · exact (hi6 rfl).elim
      · rw [h7c 24 (by decide), mul_zero]
      · rw [h8c 24 (by decide), mul_zero]
      · rw [h9c 24 (by decide), mul_zero]
      · rw [h10c 24 (by decide), mul_zero]
      · rw [h11c 24 (by decide), mul_zero]
      · rw [h12c 24 (by decide), mul_zero]
      · rw [h13c 24 (by decide), mul_zero]
      · rw [h14c 24 (by decide), mul_zero]
      · rw [h15c 24 (by decide), mul_zero]
      · rw [h16c 24 (by decide), mul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  -- Step 2: row 20 gives c 7 = 0
  have hc7 : c 7 = 0 := by
    have h20 := habove7 20 (by decide)
    rw [coeff_sum_finset, Finset.sum_eq_single (7 : Fin 17)] at h20
    · have htop : (v2Basis p 7).coeff 20 = 1 := by
        rw [v2b7]
        change (T_drop p * H_drop p).coeff (12 + 8) = 1
        rw [coeff_top_mul (hasCap_T p) (hasCap_H p), coeff_T_12, coeff_H_8]; ring
      rw [poly_coeff_smul, htop, mul_one] at h20
      exact h20
    · intro i hmem hi7; clear hmem
      revert i hi7; refine forall_fin17 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        (intro hi7; rw [poly_coeff_smul])
      · rw [h0c 20 (by decide), mul_zero]
      · rw [h1c 20 (by decide), mul_zero]
      · rw [h2c 20 (by decide), mul_zero]
      · rw [h3c 20 (by decide), mul_zero]
      · rw [h4c 20 (by decide), mul_zero]
      · rw [h5c 20 (by decide), mul_zero]
      · rw [hc6, zero_mul]
      · exact (hi7 rfl).elim
      · rw [h8c 20 (by decide), mul_zero]
      · rw [h9c 20 (by decide), mul_zero]
      · rw [h10c 20 (by decide), mul_zero]
      · rw [h11c 20 (by decide), mul_zero]
      · rw [h12c 20 (by decide), mul_zero]
      · rw [h13c 20 (by decide), mul_zero]
      · rw [h14c 20 (by decide), mul_zero]
      · rw [h15c 20 (by decide), mul_zero]
      · rw [h16c 20 (by decide), mul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  -- Helper evaluating sum at r ∈ {16, 14, 13, 11}
  have hsum_11_16 : ∀ r : ℕ, 10 < r → r ≠ 12 →
      (∑ i : Fin 17, c i • v2Basis p i).coeff r =
        c 8 * (T_drop p * Q_poly).coeff r + c 9 * (T_drop p * S_poly).coeff r +
        c 10 * (T_drop p * X).coeff r + c 11 * (H_drop p ^ 2).coeff r := by
    intro r hr10 hr12
    rw [coeff_sum_finset]
    let s4 : Finset (Fin 17) := {8, 9, 10, 11}
    have hsub : ∀ i : Fin 17, i ∉ s4 → (c i • v2Basis p i).coeff r = 0 := by
      refine forall_fin17 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        (intro hi; rw [poly_coeff_smul])
      · rw [h0c r (by omega), mul_zero]
      · rw [h1c r (by omega), mul_zero]
      · rw [h2c r (by omega), mul_zero]
      · rw [h3c r (by omega), mul_zero]
      · rw [h4c r (by omega), mul_zero]
      · by_cases hr11 : r = 11
        · subst hr11; rw [v2b5, coeff_T_11, mul_zero]
        · rw [h5c r (by omega), mul_zero]
      · rw [hc6, zero_mul]
      · rw [hc7, zero_mul]
      · exfalso; exact hi (by simp [s4])
      · exfalso; exact hi (by simp [s4])
      · exfalso; exact hi (by simp [s4])
      · exfalso; exact hi (by simp [s4])
      · rw [h12c r (by omega), mul_zero]
      · rw [h13c r (by omega), mul_zero]
      · rw [h14c r (by omega), mul_zero]
      · rw [h15c r (by omega), mul_zero]
      · rw [h16c r (by omega), mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ s4) (fun i _ hi => hsub i hi)]
    have h89 : (8 : Fin 17) ∉ ({9, 10, 11} : Finset (Fin 17)) := by decide
    have h910 : (9 : Fin 17) ∉ ({10, 11} : Finset (Fin 17)) := by decide
    have h1011 : (10 : Fin 17) ∉ ({11} : Finset (Fin 17)) := by decide
    dsimp only [s4]
    rw [Finset.sum_insert h89, Finset.sum_insert h910, Finset.sum_insert h1011, Finset.sum_singleton]
    rw [poly_coeff_smul, poly_coeff_smul, poly_coeff_smul, poly_coeff_smul, v2b8, v2b9, v2b10, v2b11]
    ring
  have hTQ_hi : HasCap 10 (T_drop p * Q_poly -
      (X ^ 16 + C p.d0 * X ^ 14 + C p.f * X ^ 13 + C p.g * X ^ 11)) := by
    have heq : T_drop p * Q_poly -
        (X ^ 16 + C p.d0 * X ^ 14 + C p.f * X ^ 13 + C p.g * X ^ 11) =
        C p.t6 * X ^ 10 + C p.t5 * X ^ 9 + C p.t3 * X ^ 7 := by
      unfold T_drop Q_poly; ring
    rw [heq]
    exact hasCap_add
      (hasCap_add (hasCap_C_mul _ (hasCap_X_pow 10))
        (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_X_pow 9))))
      (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_X_pow 7)))
  have hTS_hi : HasCap 10 (T_drop p * S_poly - (X ^ 14 + C p.d0 * X ^ 12 + C p.f * X ^ 11)) := by
    have heq : T_drop p * S_poly - (X ^ 14 + C p.d0 * X ^ 12 + C p.f * X ^ 11) =
        C p.g * X ^ 9 + C p.t6 * X ^ 8 + C p.t5 * X ^ 7 + C p.t3 * X ^ 5 := by
      unfold T_drop S_poly; ring
    rw [heq]
    repeat (first
      | refine hasCap_add ?_ ?_
      | exact hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_X_pow _)))
  have hTX_hi : HasCap 10 (T_drop p * X - (X ^ 13 + C p.d0 * X ^ 11)) := by
    have heq : T_drop p * X - (X ^ 13 + C p.d0 * X ^ 11) =
        C p.f * X ^ 10 + C p.g * X ^ 8 + C p.t6 * X ^ 7 + C p.t5 * X ^ 6 + C p.t3 * X ^ 4 := by
      unfold T_drop; ring
    rw [heq]
    repeat (first
      | refine hasCap_add ?_ ?_
      | exact hasCap_C_mul _ (hasCap_X_pow 10)
      | exact hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_X_pow _)))
  have hH2_hi : HasCap 10 (H_drop p ^ 2 -
      (X ^ 16 + C (2 * p.h) * X ^ 14 + C (2 * p.B) * X ^ 13 +
        C (p.h ^ 2) * X ^ 12 + C (2 * p.h * p.B + 2 * p.chi) * X ^ 11)) := by
    have heq : H_drop p ^ 2 -
        (X ^ 16 + C (2 * p.h) * X ^ 14 + C (2 * p.B) * X ^ 13 +
          C (p.h ^ 2) * X ^ 12 + C (2 * p.h * p.B + 2 * p.chi) * X ^ 11) =
        C (p.B ^ 2) * X ^ 10 + C (2 * p.h * p.chi) * X ^ 9 +
          C (2 * p.B * p.chi) * X ^ 8 + C (p.chi ^ 2) * X ^ 6 := by
      unfold H_drop; simp only [map_add, map_mul, map_pow, map_ofNat]; ring
    rw [heq]
    repeat (first
      | refine hasCap_add ?_ ?_
      | exact hasCap_C_mul _ (hasCap_X_pow 10)
      | exact hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_X_pow _)))
  have eval_hi : ∀ r : ℕ, 10 < r →
      (T_drop p * Q_poly).coeff r =
        (X ^ 16 + C p.d0 * X ^ 14 + C p.f * X ^ 13 + C p.g * X ^ 11 : ℝ[X]).coeff r ∧
      (T_drop p * S_poly).coeff r =
        (X ^ 14 + C p.d0 * X ^ 12 + C p.f * X ^ 11 : ℝ[X]).coeff r ∧
      (T_drop p * X).coeff r =
        (X ^ 13 + C p.d0 * X ^ 11 : ℝ[X]).coeff r ∧
      (H_drop p ^ 2).coeff r =
        (X ^ 16 + C (2 * p.h) * X ^ 14 + C (2 * p.B) * X ^ 13 +
          C (p.h ^ 2) * X ^ 12 + C (2 * p.h * p.B + 2 * p.chi) * X ^ 11 : ℝ[X]).coeff r := by
    intro r hr
    refine ⟨sub_eq_zero.mp (show (_ : ℝ) - _ = 0 by rw [← Polynomial.coeff_sub]; exact hTQ_hi r hr),
      sub_eq_zero.mp (show (_ : ℝ) - _ = 0 by rw [← Polynomial.coeff_sub]; exact hTS_hi r hr),
      sub_eq_zero.mp (show (_ : ℝ) - _ = 0 by rw [← Polynomial.coeff_sub]; exact hTX_hi r hr),
      sub_eq_zero.mp (show (_ : ℝ) - _ = 0 by rw [← Polynomial.coeff_sub]; exact hH2_hi r hr)⟩
  have h16 := habove7 16 (by decide)
  rw [hsum_11_16 16 (by decide) (by decide), (eval_hi 16 (by decide)).1,
    (eval_hi 16 (by decide)).2.1, (eval_hi 16 (by decide)).2.2.1,
    (eval_hi 16 (by decide)).2.2.2] at h16
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at h16
  norm_num at h16
  have h14 := habove7 14 (by decide)
  rw [hsum_11_16 14 (by decide) (by decide), (eval_hi 14 (by decide)).1,
    (eval_hi 14 (by decide)).2.1, (eval_hi 14 (by decide)).2.2.1,
    (eval_hi 14 (by decide)).2.2.2] at h14
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at h14
  norm_num at h14
  have h13 := habove7 13 (by decide)
  rw [hsum_11_16 13 (by decide) (by decide), (eval_hi 13 (by decide)).1,
    (eval_hi 13 (by decide)).2.1, (eval_hi 13 (by decide)).2.2.1,
    (eval_hi 13 (by decide)).2.2.2] at h13
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at h13
  norm_num at h13
  have h11 := habove7 11 (by decide)
  rw [hsum_11_16 11 (by decide) (by decide), (eval_hi 11 (by decide)).1,
    (eval_hi 11 (by decide)).2.1, (eval_hi 11 (by decide)).2.2.1,
    (eval_hi 11 (by decide)).2.2.2] at h11
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at h11
  norm_num at h11
  have hc11_eq : c 11 = -c 8 := by linarith only [h16]
  have hc9_eq : c 9 = -(p.d0 - 2 * p.h) * c 8 := by
    rw [hc11_eq] at h14
    have hring : c 8 * p.d0 + -c 8 * (2 * p.h) = (p.d0 - 2 * p.h) * c 8 := by ring
    linarith only [h14, hring]
  have hc10_eq : c 10 = -(p.f - 2 * p.B) * c 8 := by
    rw [hc11_eq] at h13
    have hring : c 8 * p.f + -c 8 * (2 * p.B) = (p.f - 2 * p.B) * c 8 := by ring
    linarith only [h13, hring]
  have hD0_prod : c 8 * (-p.D0_drop) = 0 := by
    have hcomb : c 8 * (-p.D0_drop) =
        c 8 * p.g + c 9 * p.f + c 10 * p.d0 + c 11 * (2 * p.h * p.B + 2 * p.chi) := by
      rw [hc11_eq, hc9_eq, hc10_eq]
      unfold PrefixParams.D0_drop PrefixParams.D_guard PrefixParams.g
        PrefixParams.delta PrefixParams.eps
      ring
    rw [hcomb, h11]
  have hc8 : c 8 = 0 := (mul_eq_zero.mp hD0_prod).resolve_right (neg_ne_zero.mpr hD0)
  have hc11 : c 11 = 0 := by rw [hc11_eq, hc8, neg_zero]
  have hc9 : c 9 = 0 := by rw [hc9_eq, hc8, mul_zero]
  have hc10 : c 10 = 0 := by rw [hc10_eq, hc8, mul_zero]
  have hc5 : c 5 = 0 := by
    have h12 := habove7 12 (by decide)
    rw [coeff_sum_finset, Finset.sum_eq_single (5 : Fin 17)] at h12
    · rw [poly_coeff_smul, v2b5, coeff_T_12, mul_one] at h12; exact h12
    · intro i hmem hi5; clear hmem
      revert i hi5; refine forall_fin17 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        (intro hi5; rw [poly_coeff_smul])
      · rw [h0c 12 (by decide), mul_zero]
      · rw [h1c 12 (by decide), mul_zero]
      · rw [h2c 12 (by decide), mul_zero]
      · rw [h3c 12 (by decide), mul_zero]
      · rw [h4c 12 (by decide), mul_zero]
      · exact (hi5 rfl).elim
      · rw [hc6, zero_mul]
      · rw [hc7, zero_mul]
      · rw [hc8, zero_mul]
      · rw [hc9, zero_mul]
      · rw [hc10, zero_mul]
      · rw [hc11, zero_mul]
      · rw [h12c 12 (by decide), mul_zero]
      · rw [h13c 12 (by decide), mul_zero]
      · rw [h14c 12 (by decide), mul_zero]
      · rw [h15c 12 (by decide), mul_zero]
      · rw [h16c 12 (by decide), mul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  have hc12 : c 12 = 0 := by
    have h10 := habove7 10 (by decide)
    rw [coeff_sum_finset, Finset.sum_eq_single (12 : Fin 17)] at h10
    · have htop : (v2Basis p 12).coeff 10 = 1 := by
        rw [v2b12]
        change (H_drop p * S_poly).coeff (8 + 2) = 1
        rw [coeff_top_mul (hasCap_H p) hasCap_S, coeff_H_8]
        simp [S_poly]
      rw [poly_coeff_smul, htop, mul_one] at h10; exact h10
    · intro i hmem hi12; clear hmem
      revert i hi12; refine forall_fin17 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        (intro hi12; rw [poly_coeff_smul])
      · rw [h0c 10 (by decide), mul_zero]
      · rw [h1c 10 (by decide), mul_zero]
      · rw [h2c 10 (by decide), mul_zero]
      · rw [h3c 10 (by decide), mul_zero]
      · rw [h4c 10 (by decide), mul_zero]
      · rw [hc5, zero_mul]
      · rw [hc6, zero_mul]
      · rw [hc7, zero_mul]
      · rw [hc8, zero_mul]
      · rw [hc9, zero_mul]
      · rw [hc10, zero_mul]
      · rw [hc11, zero_mul]
      · exact (hi12 rfl).elim
      · rw [h13c 10 (by decide), mul_zero]
      · rw [h14c 10 (by decide), mul_zero]
      · rw [h15c 10 (by decide), mul_zero]
      · rw [h16c 10 (by decide), mul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  have hc13 : c 13 = 0 := by
    have h9 := habove7 9 (by decide)
    rw [coeff_sum_finset, Finset.sum_eq_single (13 : Fin 17)] at h9
    · have htop : (v2Basis p 13).coeff 9 = 1 := by
        rw [v2b13]
        change (H_drop p * X).coeff (8 + 1) = 1
        rw [coeff_top_mul (hasCap_H p) hasCap_X, coeff_H_8]
        simp
      rw [poly_coeff_smul, htop, mul_one] at h9; exact h9
    · intro i hmem hi13; clear hmem
      revert i hi13; refine forall_fin17 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        (intro hi13; rw [poly_coeff_smul])
      · rw [h0c 9 (by decide), mul_zero]
      · rw [h1c 9 (by decide), mul_zero]
      · rw [h2c 9 (by decide), mul_zero]
      · rw [h3c 9 (by decide), mul_zero]
      · rw [h4c 9 (by decide), mul_zero]
      · rw [hc5, zero_mul]
      · rw [hc6, zero_mul]
      · rw [hc7, zero_mul]
      · rw [hc8, zero_mul]
      · rw [hc9, zero_mul]
      · rw [hc10, zero_mul]
      · rw [hc11, zero_mul]
      · rw [hc12, zero_mul]
      · exact (hi13 rfl).elim
      · rw [h14c 9 (by decide), mul_zero]
      · rw [h15c 9 (by decide), mul_zero]
      · rw [h16c 9 (by decide), mul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  have hc4 : c 4 = 0 := by
    have h8 := habove7 8 (by decide)
    rw [coeff_sum_finset, Finset.sum_eq_single (4 : Fin 17)] at h8
    · rw [poly_coeff_smul, v2b4, coeff_H_8, mul_one] at h8; exact h8
    · intro i hmem hi4; clear hmem
      revert i hi4; refine forall_fin17 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        (intro hi4; rw [poly_coeff_smul])
      · rw [h0c 8 (by decide), mul_zero]
      · rw [h1c 8 (by decide), mul_zero]
      · rw [h2c 8 (by decide), mul_zero]
      · rw [h3c 8 (by decide), mul_zero]
      · exact (hi4 rfl).elim
      · rw [hc5, zero_mul]
      · rw [hc6, zero_mul]
      · rw [hc7, zero_mul]
      · rw [hc8, zero_mul]
      · rw [hc9, zero_mul]
      · rw [hc10, zero_mul]
      · rw [hc11, zero_mul]
      · rw [hc12, zero_mul]
      · rw [hc13, zero_mul]
      · rw [h14c 8 (by decide), mul_zero]
      · rw [h15c 8 (by decide), mul_zero]
      · rw [h16c 8 (by decide), mul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  exact ⟨hc6, hc7, hc8, hc9, hc10, hc11, hc5, hc12, hc13, hc4⟩

/-- DROP-FLAG §3 eq. (4) & DROP-B §2 eq. (3):
When `D₀ ≠ 0`, the 17 elements of `v2Basis p` are linearly independent (hence a `17`-element
basis of `V²`, with `dim(V² / V) = 11`). -/
theorem v2Basis_linearIndependent (p : PrefixParams) (hD0 : p.D0_drop ≠ 0) :
    LinearIndependent ℝ (v2Basis p) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have habove7 : ∀ r : ℕ, 7 < r → (∑ i : Fin 17, c i • v2Basis p i).coeff r = 0 := by
    intro r _; rw [hc, Polynomial.coeff_zero]
  obtain ⟨hc6, hc7, hc8, hc9, hc10, hc11, hc5, hc12, hc13, hc4⟩ :=
    v2Basis_high_zero_of_above7 p hD0 c habove7
  let s7 : Finset (Fin 17) := {0, 1, 2, 3, 14, 15, 16}
  have hsum : ∑ i : Fin 17, c i • v2Basis p i =
      C (c 0) + C (c 1) * X + C (c 2) * X ^ 2 + C (c 16) * X ^ 3 +
      C (c 3) * X ^ 4 + C (c 15) * X ^ 5 + C (c 14) * X ^ 6 := by
    rw [← Finset.sum_subset (Finset.subset_univ s7)]
    · dsimp [s7]
      have m0 : (0 : Fin 17) ∉ ({1, 2, 3, 14, 15, 16} : Finset (Fin 17)) := by decide
      have m1 : (1 : Fin 17) ∉ ({2, 3, 14, 15, 16} : Finset (Fin 17)) := by decide
      have m2 : (2 : Fin 17) ∉ ({3, 14, 15, 16} : Finset (Fin 17)) := by decide
      have m3 : (3 : Fin 17) ∉ ({14, 15, 16} : Finset (Fin 17)) := by decide
      have m14 : (14 : Fin 17) ∉ ({15, 16} : Finset (Fin 17)) := by decide
      have m15 : (15 : Fin 17) ∉ ({16} : Finset (Fin 17)) := by decide
      rw [Finset.sum_insert m0, Finset.sum_insert m1, Finset.sum_insert m2,
        Finset.sum_insert m3, Finset.sum_insert m14, Finset.sum_insert m15, Finset.sum_singleton]
      rw [v2b0, v2b1, v2b2, v2b3, v2b14, v2b15, v2b16]
      simp only [poly_smul, Q_poly, S_poly]
      ring
    · intro i hmem hi; clear hmem
      revert i hi; refine forall_fin17 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro hi
      · exfalso; exact hi (by simp [s7])
      · exfalso; exact hi (by simp [s7])
      · exfalso; exact hi (by simp [s7])
      · exfalso; exact hi (by simp [s7])
      · simp [hc4]
      · simp [hc5]
      · simp [hc6]
      · simp [hc7]
      · simp [hc8]
      · simp [hc9]
      · simp [hc10]
      · simp [hc11]
      · simp [hc12]
      · simp [hc13]
      · exfalso; exact hi (by simp [s7])
      · exfalso; exact hi (by simp [s7])
      · exfalso; exact hi (by simp [s7])
  rw [hsum] at hc
  have h_eval : ∀ r : ℕ, (C (c 0) + C (c 1) * X + C (c 2) * X ^ 2 + C (c 16) * X ^ 3 +
      C (c 3) * X ^ 4 + C (c 15) * X ^ 5 + C (c 14) * X ^ 6).coeff r = 0 := by
    intro r; rw [hc, Polynomial.coeff_zero]
  have hc0 : c 0 = 0 := by simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] using h_eval 0
  have hc1 : c 1 = 0 := by simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] using h_eval 1
  have hc2 : c 2 = 0 := by simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] using h_eval 2
  have hc16 : c 16 = 0 := by simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] using h_eval 3
  have hc3 : c 3 = 0 := by simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] using h_eval 4
  have hc15 : c 15 = 0 := by simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] using h_eval 5
  have hc14 : c 14 = 0 := by simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] using h_eval 6
  refine forall_fin17 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> assumption

/-! ### Unconditional 6-row continuous annihilator `upperSixTest` (DROP-B §2 & DROP-UNION §1) -/

/-- Remove row `24` by `T²` and row `20` by `T H` in descending order, then read the six rows
`(28, 22, 21, 18, 17, 15)` (DROP-B §2 lines 101–114, DROP-UNION §1 lines 55–57). -/
def upperSixRows : Fin 6 → ℕ := ![28, 22, 21, 18, 17, 15]

def upperSixTest (p : PrefixParams) : ℝ[X] →ₗ[ℝ] (Fin 6 → ℝ) where
  toFun P i :=
    let r : ℕ := upperSixRows i
    let c24 := P.coeff 24
    let c20 := P.coeff 20 - c24 * (T_drop p ^ 2).coeff 20
    P.coeff r - c24 * (T_drop p ^ 2).coeff r - c20 * (T_drop p * H_drop p).coeff r
  map_add' P Q := by
    ext i
    simp only [Pi.add_apply, Polynomial.coeff_add]
    ring
  map_smul' c P := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, poly_coeff_smul, RingHom.id_apply]
    ring

lemma upperSixTest_apply (p : PrefixParams) (P : ℝ[X]) (i : Fin 6) :
    upperSixTest p P i =
      P.coeff (upperSixRows i) - P.coeff 24 * (T_drop p ^ 2).coeff (upperSixRows i) -
      (P.coeff 20 - P.coeff 24 * (T_drop p ^ 2).coeff 20) * (T_drop p * H_drop p).coeff (upperSixRows i) := rfl

lemma upperSixTest_of_hasCap16_no15 (p : PrefixParams) {P : ℝ[X]}
    (h16 : HasCap 16 P) (h15 : P.coeff 15 = 0) :
    upperSixTest p P = 0 := by
  have h24 : P.coeff 24 = 0 := h16 24 (by decide)
  have h20 : P.coeff 20 = 0 := h16 20 (by decide)
  have h28 : P.coeff 28 = 0 := h16 28 (by decide)
  have h22 : P.coeff 22 = 0 := h16 22 (by decide)
  have h21 : P.coeff 21 = 0 := h16 21 (by decide)
  have h18 : P.coeff 18 = 0 := h16 18 (by decide)
  have h17 : P.coeff 17 = 0 := h16 17 (by decide)
  ext i; revert i; refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_ <;> (
    rw [upperSixTest_apply, Pi.zero_apply]
    simp only [upperSixRows, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, h24, h20, h28, h22, h21, h18, h17, h15]; ring)

/-- DROP-B §2 lines 113–114 & DROP-UNION §1 line 57:
`upperSixTest p` annihilates every polynomial in `V²` **unconditionally** (regardless of `D₀ = 0`). -/
theorem upperSixTest_vanishes_on_V2 (p : PrefixParams) {P : ℝ[X]} (hP : P ∈ V2_sub p) :
    upperSixTest p P = 0 := by
  obtain ⟨h0c, h1c, h2c, h3c, h4c, h5c, _, _, h8c, h9c, h10c, h11c, h12c, h13c, h14c, h15c, h16c⟩ :=
    v2Basis_cap p
  rw [v2_eq_span_v2Basis] at hP
  induction hP using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨k, rfl⟩
    revert k; refine forall_fin17 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact upperSixTest_of_hasCap16_no15 p (hasCap_mono (by decide) h0c) (h0c 15 (by decide))
    · exact upperSixTest_of_hasCap16_no15 p (hasCap_mono (by decide) h1c) (h1c 15 (by decide))
    · exact upperSixTest_of_hasCap16_no15 p (hasCap_mono (by decide) h2c) (h2c 15 (by decide))
    · exact upperSixTest_of_hasCap16_no15 p (hasCap_mono (by decide) h3c) (h3c 15 (by decide))
    · exact upperSixTest_of_hasCap16_no15 p (hasCap_mono (by decide) h4c) (h4c 15 (by decide))
    · exact upperSixTest_of_hasCap16_no15 p (hasCap_mono (by decide) h5c) (h5c 15 (by decide))
    · -- T^2
      rw [v2b6]
      have htop : (T_drop p ^ 2).coeff 24 = 1 := by
        rw [sq]
        change (T_drop p * T_drop p).coeff (12 + 12) = 1
        rw [coeff_top_mul (hasCap_T p) (hasCap_T p), coeff_T_12]; ring
      ext i
      rw [upperSixTest_apply, Pi.zero_apply, htop]; ring
    · -- TH
      rw [v2b7]
      have h24 : (T_drop p * H_drop p).coeff 24 = 0 :=
        hasCap_mul (hasCap_T p) (hasCap_H p) 24 (by decide)
      have h20 : (T_drop p * H_drop p).coeff 20 = 1 := by
        change (T_drop p * H_drop p).coeff (12 + 8) = 1
        rw [coeff_top_mul (hasCap_T p) (hasCap_H p), coeff_T_12, coeff_H_8]; ring
      ext i
      rw [upperSixTest_apply, Pi.zero_apply, h24, h20]; ring
    · -- TQ
      refine upperSixTest_of_hasCap16_no15 p h8c ?_
      rw [v2b8]
      have heq : T_drop p * Q_poly =
          X ^ 16 + C p.d0 * X ^ 14 + C p.f * X ^ 13 + C p.g * X ^ 11 +
          C p.t6 * X ^ 10 + C p.t5 * X ^ 9 + C p.t3 * X ^ 7 := by
        unfold T_drop Q_poly; ring
      rw [heq]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      norm_num
    · exact upperSixTest_of_hasCap16_no15 p (hasCap_mono (by decide) h9c) (h9c 15 (by decide))
    · exact upperSixTest_of_hasCap16_no15 p (hasCap_mono (by decide) h10c) (h10c 15 (by decide))
    · refine upperSixTest_of_hasCap16_no15 p h11c ?_
      rw [v2b11, sq]
      exact no7_mul_row15 (hasCap_H p) (coeff_H_7 p) (hasCap_H p) (coeff_H_7 p)
    · exact upperSixTest_of_hasCap16_no15 p (hasCap_mono (by decide) h12c) (h12c 15 (by decide))
    · exact upperSixTest_of_hasCap16_no15 p (hasCap_mono (by decide) h13c) (h13c 15 (by decide))
    · exact upperSixTest_of_hasCap16_no15 p (hasCap_mono (by decide) h14c) (h14c 15 (by decide))
    · exact upperSixTest_of_hasCap16_no15 p (hasCap_mono (by decide) h15c) (h15c 15 (by decide))
    · exact upperSixTest_of_hasCap16_no15 p (hasCap_mono (by decide) h16c) (h16c 15 (by decide))
  | zero => exact map_zero _
  | add x y _ _ ihx ihy => rw [map_add, ihx, ihy, add_zero]
  | smul a x _ ihx => rw [map_smul, ihx, smul_zero]

/-- Helper evaluating `upperSixTest p (T_drop p * R)` on rows `(18, 17, 15)` (indices `3, 4, 5`)
for any `R` of degree `≤ 8` with `R.coeff 7 = 0`:
rows `(18, 17, 15)` equal `(K₀, K₁, f K₀ + d₀ K₁ + K₂)` where `K = pi8653 p R`. -/
private lemma upperSixTest_T_mul_deg8_no7 (p : PrefixParams) {R : ℝ[X]}
    (hcap : HasCap 8 R) (h7 : R.coeff 7 = 0) :
    let u := upperSixTest p (T_drop p * R)
    u 3 = pi8653 p R 0 ∧
    u 4 = pi8653 p R 1 ∧
    u 5 = p.f * pi8653 p R 0 + p.d0 * pi8653 p R 1 + pi8653 p R 2 := by
  obtain ⟨c8, c4, c2, c1, c0, hR⟩ := decomp_deg8_no7 p hcap h7
  let k0 := pi8653 p R 0
  let k1 := pi8653 p R 1
  let k2 := pi8653 p R 2
  have hmul : T_drop p * R =
      c8 • v2Basis p 7 + c4 • v2Basis p 8 + c2 • v2Basis p 9 +
      c1 • v2Basis p 10 + c0 • v2Basis p 5 +
      T_drop p * (C k0 * X ^ 6 + C k1 * X ^ 5 + C k2 * X ^ 3) := by
    rw [hR, v2b7, v2b8, v2b9, v2b10, v2b5]
    dsimp [k0, k1, k2]
    simp only [poly_smul]
    ring
  have hv2 : upperSixTest p (c8 • v2Basis p 7 + c4 • v2Basis p 8 + c2 • v2Basis p 9 +
      c1 • v2Basis p 10 + c0 • v2Basis p 5) = 0 := by
    apply upperSixTest_vanishes_on_V2
    rw [v2_eq_span_v2Basis]
    have hb : ∀ idx : Fin 17, v2Basis p idx ∈ Submodule.span ℝ (Set.range (v2Basis p)) :=
      fun idx => Submodule.subset_span ⟨idx, rfl⟩
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (hb 7)) (Submodule.smul_mem _ _ (hb 8)))
      (Submodule.smul_mem _ _ (hb 9))) (Submodule.smul_mem _ _ (hb 10)))
      (Submodule.smul_mem _ _ (hb 5))
  intro u
  have hu_eq : u = upperSixTest p (T_drop p * (C k0 * X ^ 6 + C k1 * X ^ 5 + C k2 * X ^ 3)) := by
    dsimp [u]; rw [hmul, map_add, hv2, zero_add]
  have hlow_cap : HasCap 18 (T_drop p * (C k0 * X ^ 6 + C k1 * X ^ 5 + C k2 * X ^ 3)) :=
    hasCap_mul (hasCap_T p)
      (hasCap_add (hasCap_add (hasCap_C_mul _ (hasCap_X_pow 6))
        (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_X_pow 5))))
        (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_X_pow 3))))
  have h24 : (T_drop p * (C k0 * X ^ 6 + C k1 * X ^ 5 + C k2 * X ^ 3)).coeff 24 = 0 :=
    hlow_cap 24 (by decide)
  have h20 : (T_drop p * (C k0 * X ^ 6 + C k1 * X ^ 5 + C k2 * X ^ 3)).coeff 20 = 0 :=
    hlow_cap 20 (by decide)
  have hexp : T_drop p * (C k0 * X ^ 6 + C k1 * X ^ 5 + C k2 * X ^ 3) -
      (C k0 * X ^ 18 + C k1 * X ^ 17 + C (p.d0 * k0) * X ^ 16 +
        C (p.f * k0 + p.d0 * k1 + k2) * X ^ 15) =
      C (p.f * k1) * X ^ 14 + C (p.g * k0 + p.d0 * k2) * X ^ 13 +
      C (p.t6 * k0 + p.g * k1 + p.f * k2) * X ^ 12 +
      C (p.t5 * k0 + p.t6 * k1) * X ^ 11 +
      C (p.t5 * k1 + p.g * k2) * X ^ 10 +
      C (p.t3 * k0 + p.t6 * k2) * X ^ 9 +
      C (p.t3 * k1 + p.t5 * k2) * X ^ 8 +
      C (p.t3 * k2) * X ^ 6 := by
    unfold T_drop; simp only [map_add, map_mul]; ring
  have hrem_cap : HasCap 14 (T_drop p * (C k0 * X ^ 6 + C k1 * X ^ 5 + C k2 * X ^ 3) -
      (C k0 * X ^ 18 + C k1 * X ^ 17 + C (p.d0 * k0) * X ^ 16 +
        C (p.f * k0 + p.d0 * k1 + k2) * X ^ 15)) := by
    rw [hexp]
    repeat (first
      | refine hasCap_add ?_ ?_
      | exact hasCap_C_mul _ (hasCap_X_pow 14)
      | exact hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_X_pow _)))
  have heval : ∀ r : ℕ, 14 < r →
      (T_drop p * (C k0 * X ^ 6 + C k1 * X ^ 5 + C k2 * X ^ 3)).coeff r =
      (C k0 * X ^ 18 + C k1 * X ^ 17 + C (p.d0 * k0) * X ^ 16 +
        C (p.f * k0 + p.d0 * k1 + k2) * X ^ 15).coeff r :=
    fun r hr => sub_eq_zero.mp (show (_ : ℝ) - _ = 0 by rw [← Polynomial.coeff_sub]; exact hrem_cap r hr)
  rw [hu_eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [upperSixTest_apply]
    have hr : upperSixRows 3 = 18 := rfl
    rw [hr, h24, h20, heval 18 (by decide)]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; norm_num
    rfl
  · rw [upperSixTest_apply]
    have hr : upperSixRows 4 = 17 := rfl
    rw [hr, h24, h20, heval 17 (by decide)]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; norm_num
    rfl
  · rw [upperSixTest_apply]
    have hr : upperSixRows 5 = 15 := rfl
    rw [hr, h24, h20, heval 15 (by decide)]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; norm_num
    rfl

/-! ### A-stratum multiplication injectivity `u ↦ M_A u mod V²` (DROP-FLAG §3 & DROP-UNION §1) -/

/-- Fifth gate of history A: `M_A = (T + ω H + P)(Q + a S + b X)` with `P ∈ E_+` (DROP-FLAG §3). -/
def M_A_poly (p : PrefixParams) (a b ω : ℝ) (P : ℝ[X]) : ℝ[X] :=
  (T_drop p + C ω * H_drop p + P) * monicQuartic a b

/-- DROP-FLAG §3 lines 225–233 & DROP-UNION §1 lines 44–46:
Under the open guards `h + a - d₀ ≠ 0` and `D(a, b) ≠ 0`, `u ↦ upperSixTest p (M_A * u)`
is injective on `V⁺` (and therefore `M_A * u ∈ V² → u = 0` for all `u ∈ V⁺`). -/
theorem A_upperSix_mul_injective (p : PrefixParams) {a b ω : ℝ} {P : ℝ[X]}
    (hP : P ∈ EPlus_sub)
    (h_om : p.h + a - p.d0 ≠ 0) (hDab : p.D_guard a b ≠ 0)
    {u : ℝ[X]} (hu : u ∈ VPlus_sub p)
    (hzero : upperSixTest p (M_A_poly p a b ω P * u) = 0) :
    u = 0 := by
  rcases (mem_EPlus_iff P).mp hP with ⟨pQ, pS, pX, rfl⟩
  rcases (mem_VPlus_iff p u).mp hu with ⟨uT, uH, uQ, uS, uX, rfl⟩
  let M := M_A_poly p a b ω (eplusPoly pQ pS pX)
  have hM_cap : HasCap 16 M := by
    dsimp [M, M_A_poly]
    refine hasCap_mul ?_ (hasCap_monicQuartic a b)
    exact hasCap_add
      (hasCap_add (hasCap_T p) (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_H p))))
      (hasCap_mono (by decide) (hasCap_eplus pQ pS pX))
  have hM_16 : M.coeff 16 = 1 := by
    dsimp [M, M_A_poly]
    change ((T_drop p + C ω * H_drop p + eplusPoly pQ pS pX) * monicQuartic a b).coeff (12 + 4) = 1
    rw [coeff_top_mul
      (hasCap_add (hasCap_add (hasCap_T p) (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_H p))))
        (hasCap_mono (by decide) (hasCap_eplus pQ pS pX)))
      (hasCap_monicQuartic a b)]
    have h1 : (T_drop p + C ω * H_drop p + eplusPoly pQ pS pX).coeff 12 = 1 := by
      rw [Polynomial.coeff_add, Polynomial.coeff_add, coeff_T_12, Polynomial.coeff_C_mul, hasCap_H p 12 (by decide),
        hasCap_eplus pQ pS pX 12 (by decide)]
      ring
    have h2 : (monicQuartic a b).coeff 4 = 1 := by
      unfold monicQuartic Q_poly S_poly
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X]; norm_num
    rw [h1, h2, mul_one]
  -- 1. Row 28 forces uT = 0
  have huT : uT = 0 := by
    have h0_28 := congrFun hzero 0
    simp only [Pi.zero_apply] at h0_28
    have hrest_cap : HasCap 24 (M * (C uH * H_drop p + eplusPoly uQ uS uX)) :=
      hasCap_mul hM_cap
        (hasCap_add (hasCap_C_mul _ (hasCap_H p))
          (hasCap_mono (by decide) (hasCap_eplus uQ uS uX)))
    have hsplit : M * (C uT * T_drop p + C uH * H_drop p + eplusPoly uQ uS uX) =
        C uT * (M * T_drop p) + M * (C uH * H_drop p + eplusPoly uQ uS uX) := by ring
    change upperSixTest p (M * (C uT * T_drop p + C uH * H_drop p + eplusPoly uQ uS uX)) 0 = 0 at h0_28
    rw [upperSixTest_apply] at h0_28; change _ - _ - _ = 0 at h0_28; simp only [show upperSixRows 0 = 28 from rfl] at h0_28
    have hT2_28 : (T_drop p ^ 2).coeff 28 = 0 := by
      rw [sq]; exact hasCap_mul (hasCap_T p) (hasCap_T p) 28 (by decide)
    have hTH_28 : (T_drop p * H_drop p).coeff 28 = 0 :=
      hasCap_mul (hasCap_T p) (hasCap_H p) 28 (by decide)
    rw [hT2_28, hTH_28, mul_zero, mul_zero, sub_zero, sub_zero] at h0_28
    rw [hsplit, Polynomial.coeff_add, hrest_cap 28 (by decide), add_zero, Polynomial.coeff_C_mul] at h0_28
    have hMT_28 : (M * T_drop p).coeff 28 = 1 := by
      change (M * T_drop p).coeff (16 + 12) = 1
      rw [coeff_top_mul hM_cap (hasCap_T p), hM_16, coeff_T_12, mul_one]
    rw [hMT_28, mul_one] at h0_28
    exact h0_28
  subst huT
  simp only [map_zero, zero_mul, zero_add] at hzero ⊢
  -- 2. Row 22 (index 1 of upperSixTest) forces uH = 0
  have huH : uH = 0 := by
    have h1_22 := congrFun hzero 1
    simp only [Pi.zero_apply] at h1_22
    let Low := C uH * ((C ω * H_drop p + eplusPoly pQ pS pX) * monicQuartic a b * H_drop p) +
        M * eplusPoly uQ uS uX
    have hlow20 : HasCap 20 Low := by
      dsimp [Low]
      refine hasCap_add (hasCap_C_mul _ ?_) (hasCap_mul hM_cap (hasCap_eplus uQ uS uX))
      exact hasCap_mul
        (hasCap_mul (hasCap_add (hasCap_C_mul _ (hasCap_H p))
          (hasCap_mono (by decide) (hasCap_eplus pQ pS pX)))
          (hasCap_monicQuartic a b))
        (hasCap_H p)
    let R_eH := monicQuartic a b * H_drop p - T_drop p
    have hsplit : M * (C uH * H_drop p + eplusPoly uQ uS uX) =
        uH • v2Basis p 6 + C uH * (T_drop p * R_eH) + Low := by
      rw [v2b6]
      dsimp [M, M_A_poly, R_eH, Low]
      simp only [poly_smul]
      ring
    have hv2_6 : upperSixTest p (uH • v2Basis p 6) = 0 :=
      upperSixTest_vanishes_on_V2 p (by
        rw [v2_eq_span_v2Basis]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨6, rfl⟩))
    change upperSixTest p (M * (C uH * H_drop p + eplusPoly uQ uS uX)) 1 = 0 at h1_22
    rw [hsplit, map_add, map_add, hv2_6, zero_add] at h1_22
    simp only [Pi.add_apply] at h1_22
    have hTH22 : (T_drop p * H_drop p).coeff 22 = 0 :=
      hasCap_mul (hasCap_T p) (hasCap_H p) 22 (by decide)
    have hlow_1 : upperSixTest p Low 1 = 0 := by
      rw [upperSixTest_apply]
      simp only [show upperSixRows 1 = 22 from rfl, hlow20 24 (by decide), hlow20 22 (by decide), hTH22]
      ring
    rw [hlow_1, add_zero] at h1_22
    have hReH_eq : R_eH =
        C (p.h + a - p.d0) * X ^ 10 + C (p.B + b - p.f) * X ^ 9 +
        C (a * p.h) * X ^ 8 + C (p.chi + a * p.B + b * p.h - p.g) * X ^ 7 +
        C (b * p.B - p.t6) * X ^ 6 + C (a * p.chi - p.t5) * X ^ 5 +
        C (b * p.chi) * X ^ 4 - C p.t3 * X ^ 3 := by
      dsimp [R_eH]
      unfold monicQuartic H_drop T_drop Q_poly S_poly
      simp only [map_add, map_sub, map_mul]; ring
    have hReH_cap : HasCap 10 R_eH := by
      rw [hReH_eq]
      repeat (first
        | refine hasCap_add ?_ ?_
        | refine hasCap_sub ?_ ?_
        | exact hasCap_C_mul _ (hasCap_X_pow 10)
        | exact hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_X_pow _)))
    have hReH_10 : R_eH.coeff 10 = p.h + a - p.d0 := by
      rw [hReH_eq]
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; norm_num
    have hTReH_cap : HasCap 22 (T_drop p * R_eH) := hasCap_mul (hasCap_T p) hReH_cap
    have hTReH_24 : (C uH * (T_drop p * R_eH)).coeff 24 = 0 :=
      hasCap_C_mul uH hTReH_cap 24 (by decide)
    rw [upperSixTest_apply] at h1_22; simp only [show upperSixRows 1 = 22 from rfl] at h1_22
    rw [hTReH_24, hTH22, zero_mul, mul_zero, sub_zero, sub_zero, Polynomial.coeff_C_mul] at h1_22
    have htop22 : (T_drop p * R_eH).coeff 22 = p.h + a - p.d0 := by
      change (T_drop p * R_eH).coeff (12 + 10) = p.h + a - p.d0
      rw [coeff_top_mul (hasCap_T p) hReH_cap, coeff_T_12, hReH_10, one_mul]
    rw [htop22] at h1_22
    exact (mul_eq_zero.mp h1_22).resolve_right h_om
  subst huH
  simp only [map_zero, zero_mul, zero_add] at hzero ⊢
  -- 3. Remaining rows (18, 17, 15) detect uE = eplusPoly uQ uS uX via J_mat p a b!
  let R_eu : ℝ[X] := monicQuartic a b * eplusPoly uQ uS uX
  have hReu_cap : HasCap 8 R_eu := hasCap_mul (hasCap_monicQuartic a b) (hasCap_eplus uQ uS uX)
  have hReu_7 : R_eu.coeff 7 = 0 := by
    have heq : R_eu =
        C uQ * X ^ 8 + C (a * uQ + uS) * X ^ 6 + C (b * uQ + uX) * X ^ 5 +
        C (a * uS) * X ^ 4 + C (b * uS + a * uX) * X ^ 3 + C (b * uX) * X ^ 2 := by
      dsimp [R_eu]; unfold monicQuartic eplusPoly Q_poly S_poly
      simp only [map_add, map_mul]; ring
    rw [heq]; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; norm_num
  have hsplit_uE : M * eplusPoly uQ uS uX =
      T_drop p * R_eu + (C ω * H_drop p + eplusPoly pQ pS pX) * R_eu := by
    dsimp [M, M_A_poly, R_eu]; ring
  have hrem_zero : upperSixTest p ((C ω * H_drop p + eplusPoly pQ pS pX) * R_eu) = 0 := by
    have h1 : HasCap 8 (C ω * H_drop p + eplusPoly pQ pS pX) :=
      hasCap_add (hasCap_C_mul _ (hasCap_H p)) (hasCap_mono (by decide) (hasCap_eplus pQ pS pX))
    have h1_7 : (C ω * H_drop p + eplusPoly pQ pS pX).coeff 7 = 0 := by
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, coeff_H_7, mul_zero, zero_add]
      exact hasCap_eplus pQ pS pX 7 (by decide)
    exact upperSixTest_of_hasCap16_no15 p (hasCap_mul h1 hReu_cap)
      (no7_mul_row15 h1 h1_7 hReu_cap hReu_7)
  change upperSixTest p (M * eplusPoly uQ uS uX) = 0 at hzero
  rw [hsplit_uE, map_add, hrem_zero, add_zero] at hzero
  obtain ⟨h18, h17, h15⟩ := upperSixTest_T_mul_deg8_no7 p hReu_cap hReu_7
  have h3 := congrFun hzero 3; simp only [Pi.zero_apply] at h3
  have h4 := congrFun hzero 4; simp only [Pi.zero_apply] at h4
  have h5 := congrFun hzero 5; simp only [Pi.zero_apply] at h5
  rw [h3] at h18; rw [h4] at h17; rw [h5] at h15
  have hk0 : pi8653 p R_eu 0 = 0 := h18.symm
  have hk1 : pi8653 p R_eu 1 = 0 := h17.symm
  have hk2 : pi8653 p R_eu 2 = 0 := by rw [hk0, hk1] at h15; linarith only [h15]
  have hpi0 : pi8653 p R_eu = 0 := by
    ext i; revert i; exact forall_fin3 hk0 hk1 hk2
  dsimp [R_eu] at hpi0
  rw [pi8653_mul_eplus] at hpi0
  have h0_0 := congrFun hpi0 0
  have h0_1 := congrFun hpi0 1
  have h0_2 := congrFun hpi0 2
  simp only [J_mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.zero_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0_0 h0_1 h0_2
  have huS : uS = -(a - p.h) * uQ := by
    have hring : (a - p.h) * uQ + 1 * uS + 0 * uX = (a - p.h) * uQ + uS := by ring
    linarith only [h0_0, hring]
  have huX : uX = -(b - p.B) * uQ := by
    have hring : (b - p.B) * uQ + 0 * uS + 1 * uX = (b - p.B) * uQ + uX := by ring
    linarith only [h0_1, hring]
  have huQ_prod : uQ * (-p.D_guard a b) = 0 := by
    have : uQ * (-p.D_guard a b) = -p.chi * uQ + b * uS + a * uX := by
      rw [huS, huX]; unfold PrefixParams.D_guard; ring
    rw [this, h0_2]
  have huQ : uQ = 0 := (mul_eq_zero.mp huQ_prod).resolve_right (neg_ne_zero.mpr hDab)
  have huS0 : uS = 0 := by rw [huS, huQ, mul_zero]
  have huX0 : uX = 0 := by rw [huX, huQ, mul_zero]
  subst huQ huS0 huX0
  unfold eplusPoly; simp

theorem A_mul_mod_V2_injective (p : PrefixParams) {a b ω : ℝ} {P : ℝ[X]}
    (hP : P ∈ EPlus_sub)
    (h_om : p.h + a - p.d0 ≠ 0) (hDab : p.D_guard a b ≠ 0)
    {u : ℝ[X]} (hu : u ∈ VPlus_sub p)
    (hmem : M_A_poly p a b ω P * u ∈ V2_sub p) :
    u = 0 :=
  A_upperSix_mul_injective p hP h_om hDab hu (upperSixTest_vanishes_on_V2 p hmem)

/-! ### B-stratum multiplication injectivity across `D₀ = 0` (DROP-B §2 & DROP-UNION §1) -/

/-- Fifth gate of history B: `M_B = (T + ρ H + ψ)(H + L)` with `ψ, L ∈ E_+` (DROP-B §1 eq. (1)). -/
def M_B_poly (p : PrefixParams) (ρ : ℝ) (ψ L : ℝ[X]) : ℝ[X] :=
  (T_drop p + C ρ * H_drop p + ψ) * (H_drop p + L)

/-- DROP-B §2 lines 100–114 & DROP-UNION §1 lines 53–63:
Whenever `K = π((H + L) L₀ - T) ≠ 0`, `w ↦ upperSixTest p (M_B * w)` is injective on `V₈⁺`
**unconditionally across `D₀ = 0`** (never dividing by `D₀`), and in particular `M_B * w ∈ V² → w = 0`. -/
theorem B_upperSix_mul_injective (p : PrefixParams) {ρ : ℝ} {ψ L : ℝ[X]}
    (hψ : ψ ∈ EPlus_sub) (hL : L ∈ EPlus_sub)
    (hK : K_drop p L ≠ 0)
    {w : ℝ[X]} (hw : w ∈ V8Plus_sub p)
    (hzero : upperSixTest p (M_B_poly p ρ ψ L * w) = 0) :
    w = 0 := by
  rcases (mem_EPlus_iff ψ).mp hψ with ⟨pQ, pS, pX, rfl⟩
  rcases (mem_EPlus_iff L).mp hL with ⟨lQ, lS, lX, rfl⟩
  rcases (mem_V8Plus_iff p w).mp hw with ⟨wH, wQ, wS, wX, rfl⟩
  let ψe := eplusPoly pQ pS pX
  let Le := eplusPoly lQ lS lX
  let M := M_B_poly p ρ ψe Le
  have hM_cap : HasCap 20 M := by
    dsimp [M, M_B_poly]
    exact hasCap_mul
      (hasCap_add (hasCap_add (hasCap_T p) (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_H p))))
        (hasCap_mono (by decide) (hasCap_eplus pQ pS pX)))
      (hasCap_add (hasCap_H p) (hasCap_mono (by decide) (hasCap_eplus lQ lS lX)))
  have hM_20 : M.coeff 20 = 1 := by
    dsimp [M, M_B_poly]
    change ((T_drop p + C ρ * H_drop p + ψe) * (H_drop p + Le)).coeff (12 + 8) = 1
    rw [coeff_top_mul
      (hasCap_add (hasCap_add (hasCap_T p) (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_H p))))
        (hasCap_mono (by decide) (hasCap_eplus pQ pS pX)))
      (hasCap_add (hasCap_H p) (hasCap_mono (by decide) (hasCap_eplus lQ lS lX)))]
    have h1 : (T_drop p + C ρ * H_drop p + ψe).coeff 12 = 1 := by
      rw [Polynomial.coeff_add, Polynomial.coeff_add, coeff_T_12, Polynomial.coeff_C_mul, hasCap_H p 12 (by decide),
        hasCap_eplus pQ pS pX 12 (by decide)]; ring
    have h2 : (H_drop p + Le).coeff 8 = 1 := by
      rw [Polynomial.coeff_add, coeff_H_8, hasCap_eplus lQ lS lX 8 (by decide), add_zero]
    rw [h1, h2, mul_one]
  -- 1. Row 28 forces wH = 0
  have hwH : wH = 0 := by
    have h0_28 := congrFun hzero 0
    simp only [Pi.zero_apply] at h0_28
    have hrest_cap : HasCap 24 (M * eplusPoly wQ wS wX) :=
      hasCap_mul hM_cap (hasCap_eplus wQ wS wX)
    have hsplit : M * (C wH * H_drop p + eplusPoly wQ wS wX) =
        C wH * (M * H_drop p) + M * eplusPoly wQ wS wX := by ring
    change upperSixTest p (M * (C wH * H_drop p + eplusPoly wQ wS wX)) 0 = 0 at h0_28
    rw [upperSixTest_apply] at h0_28; change _ - _ - _ = 0 at h0_28; simp only [show upperSixRows 0 = 28 from rfl] at h0_28
    have hT2_28 : (T_drop p ^ 2).coeff 28 = 0 := by
      rw [sq]; exact hasCap_mul (hasCap_T p) (hasCap_T p) 28 (by decide)
    have hTH_28 : (T_drop p * H_drop p).coeff 28 = 0 :=
      hasCap_mul (hasCap_T p) (hasCap_H p) 28 (by decide)
    rw [hT2_28, hTH_28, mul_zero, mul_zero, sub_zero, sub_zero] at h0_28
    rw [hsplit, Polynomial.coeff_add, hrest_cap 28 (by decide), add_zero, Polynomial.coeff_C_mul] at h0_28
    have hMH_28 : (M * H_drop p).coeff 28 = 1 := by
      change (M * H_drop p).coeff (20 + 8) = 1
      rw [coeff_top_mul hM_cap (hasCap_H p), hM_20, coeff_H_8, mul_one]
    rw [hMH_28, mul_one] at h0_28
    exact h0_28
  subst hwH
  simp only [map_zero, zero_mul, zero_add] at hzero ⊢
  -- 2. Rows 22 and 21 force wS = δ wQ and wX = ε wQ
  have hw_prop : wS = p.delta * wQ ∧ wX = p.eps * wQ := by
    let wE := eplusPoly wQ wS wX
    let Y := C ρ * H_drop p + ψe
    let Low := (T_drop p * Le + Y * (H_drop p + Le)) * wE
    have hlow20 : HasCap 20 Low := by
      dsimp [Low]
      refine hasCap_mul ?_ (hasCap_eplus wQ wS wX)
      refine hasCap_add (hasCap_mul (hasCap_T p) (hasCap_eplus lQ lS lX)) ?_
      exact hasCap_mul
        (hasCap_add (hasCap_C_mul _ (hasCap_H p)) (hasCap_mono (by decide) (hasCap_eplus pQ pS pX)))
        (hasCap_add (hasCap_H p) (hasCap_mono (by decide) (hasCap_eplus lQ lS lX)))
    let R_Hw := H_drop p * wE - C wQ * T_drop p
    have hsplit : M * wE =
        wQ • v2Basis p 6 + T_drop p * R_Hw + Low := by
      rw [v2b6]
      dsimp [M, M_B_poly, Y, R_Hw, Low]
      simp only [poly_smul]; ring
    have hv2_6 : upperSixTest p (wQ • v2Basis p 6) = 0 :=
      upperSixTest_vanishes_on_V2 p (by
        rw [v2_eq_span_v2Basis]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨6, rfl⟩))
    have hRHw_eq : R_Hw =
        C (wS - p.delta * wQ) * X ^ 10 + C (wX - p.eps * wQ) * X ^ 9 +
        C (p.h * wS) * X ^ 8 + C (p.chi * wQ + p.B * wS + p.h * wX - p.g * wQ) * X ^ 7 +
        C (p.B * wX - p.t6 * wQ) * X ^ 6 + C (p.chi * wS - p.t5 * wQ) * X ^ 5 +
        C (p.chi * wX) * X ^ 4 - C (p.t3 * wQ) * X ^ 3 := by
      dsimp [R_Hw, wE]
      unfold H_drop T_drop eplusPoly Q_poly S_poly PrefixParams.delta PrefixParams.eps
      simp only [map_add, map_sub, map_mul]; ring
    have hRHw_cap : HasCap 10 R_Hw := by
      rw [hRHw_eq]
      repeat (first
        | refine hasCap_add ?_ ?_
        | refine hasCap_sub ?_ ?_
        | exact hasCap_C_mul _ (hasCap_X_pow 10)
        | exact hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_X_pow _)))
    have hTRHw_cap : HasCap 22 (T_drop p * R_Hw) := hasCap_mul (hasCap_T p) hRHw_cap
    have h1 := congrFun hzero 1; simp only [Pi.zero_apply] at h1
    have h2 := congrFun hzero 2; simp only [Pi.zero_apply] at h2
    change upperSixTest p (M * wE) 1 = 0 at h1
    change upperSixTest p (M * wE) 2 = 0 at h2
    rw [hsplit, map_add, map_add, hv2_6, zero_add] at h1 h2
    simp only [Pi.add_apply] at h1 h2
    have hTH_22 : (T_drop p * H_drop p).coeff 22 = 0 :=
      hasCap_mul (hasCap_T p) (hasCap_H p) 22 (by decide)
    have hTH_21 : (T_drop p * H_drop p).coeff 21 = 0 :=
      hasCap_mul (hasCap_T p) (hasCap_H p) 21 (by decide)
    have hlow_1 : upperSixTest p Low 1 = 0 := by
      rw [upperSixTest_apply]
      simp only [show upperSixRows 1 = 22 from rfl, hlow20 24 (by decide), hlow20 22 (by decide), hTH_22]; ring
    have hlow_2 : upperSixTest p Low 2 = 0 := by
      rw [upperSixTest_apply]
      simp only [show upperSixRows 2 = 21 from rfl, hlow20 24 (by decide), hlow20 21 (by decide), hTH_21]; ring
    rw [hlow_1, add_zero] at h1
    rw [hlow_2, add_zero] at h2
    rw [upperSixTest_apply] at h1; simp only [show upperSixRows 1 = 22 from rfl] at h1
    rw [upperSixTest_apply] at h2; simp only [show upperSixRows 2 = 21 from rfl] at h2
    rw [hTRHw_cap 24 (by decide), hTH_22, zero_mul, mul_zero, sub_zero, sub_zero] at h1
    rw [hTRHw_cap 24 (by decide), hTH_21, zero_mul, mul_zero, sub_zero, sub_zero] at h2
    have hRHw_rem_cap : HasCap 8
        (R_Hw - (C (wS - p.delta * wQ) * X ^ 10 + C (wX - p.eps * wQ) * X ^ 9)) := by
      have heq2 : R_Hw - (C (wS - p.delta * wQ) * X ^ 10 + C (wX - p.eps * wQ) * X ^ 9) =
          C (p.h * wS) * X ^ 8 + C (p.chi * wQ + p.B * wS + p.h * wX - p.g * wQ) * X ^ 7 +
          C (p.B * wX - p.t6 * wQ) * X ^ 6 + C (p.chi * wS - p.t5 * wQ) * X ^ 5 +
          C (p.chi * wX) * X ^ 4 - C (p.t3 * wQ) * X ^ 3 := by
        rw [hRHw_eq]; ring
      rw [heq2]
      repeat (first
        | refine hasCap_add ?_ ?_
        | refine hasCap_sub ?_ ?_
        | exact hasCap_C_mul _ (hasCap_X_pow 8)
        | exact hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_X_pow _)))
    have hTR_rem20 : HasCap 20
        (T_drop p * R_Hw - T_drop p * (C (wS - p.delta * wQ) * X ^ 10 + C (wX - p.eps * wQ) * X ^ 9)) := by
      rw [← mul_sub]; exact hasCap_mul (hasCap_T p) hRHw_rem_cap
    have hT_top_rem20 : HasCap 20
        (T_drop p * (C (wS - p.delta * wQ) * X ^ 10 + C (wX - p.eps * wQ) * X ^ 9) -
          (C (wS - p.delta * wQ) * X ^ 22 + C (wX - p.eps * wQ) * X ^ 21)) := by
      have heq3 : T_drop p * (C (wS - p.delta * wQ) * X ^ 10 + C (wX - p.eps * wQ) * X ^ 9) -
          (C (wS - p.delta * wQ) * X ^ 22 + C (wX - p.eps * wQ) * X ^ 21) =
          (C p.d0 * X ^ 10 + C p.f * X ^ 9 + C p.g * X ^ 7 + C p.t6 * X ^ 6 +
            C p.t5 * X ^ 5 + C p.t3 * X ^ 3) *
            (C (wS - p.delta * wQ) * X ^ 10 + C (wX - p.eps * wQ) * X ^ 9) := by
        unfold T_drop; ring
      rw [heq3]
      refine hasCap_mul ?_
        (hasCap_add (hasCap_C_mul _ (hasCap_X_pow 10))
          (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_X_pow 9))))
      repeat (first
        | refine hasCap_add ?_ ?_
        | exact hasCap_C_mul _ (hasCap_X_pow 10)
        | exact hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_X_pow _)))
    have h22_eq : (T_drop p * R_Hw).coeff 22 = wS - p.delta * wQ := by
      have ha := sub_eq_zero.mp (show (_ : ℝ) - _ = 0 by rw [← Polynomial.coeff_sub]; exact hTR_rem20 22 (by decide))
      have hb := sub_eq_zero.mp (show (_ : ℝ) - _ = 0 by rw [← Polynomial.coeff_sub]; exact hT_top_rem20 22 (by decide))
      rw [ha, hb]; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; norm_num
    have h21_eq : (T_drop p * R_Hw).coeff 21 = wX - p.eps * wQ := by
      have ha := sub_eq_zero.mp (show (_ : ℝ) - _ = 0 by rw [← Polynomial.coeff_sub]; exact hTR_rem20 21 (by decide))
      have hb := sub_eq_zero.mp (show (_ : ℝ) - _ = 0 by rw [← Polynomial.coeff_sub]; exact hT_top_rem20 21 (by decide))
      rw [ha, hb]; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; norm_num
    rw [h22_eq] at h1; rw [h21_eq] at h2
    exact ⟨by linarith only [h1], by linarith only [h2]⟩
  obtain ⟨hwS, hwX⟩ := hw_prop
  -- 3. Now eplusPoly wQ wS wX = wQ • L0_drop p, and DROP-B line 106 identity reduces rows (18, 17, 15) to K_drop p Le!
  have hw_L0 : eplusPoly wQ wS wX = wQ • L0_drop p := by
    rw [hwS, hwX, poly_smul]; unfold eplusPoly L0_drop; simp only [map_mul]; ring
  rw [hw_L0] at hzero ⊢
  rw [mul_smul_comm, map_smul] at hzero
  let R := (H_drop p + Le) * L0_drop p - T_drop p
  let Y := C ρ * H_drop p + ψe
  have hid_106 : M * L0_drop p =
      (1 : ℝ) • v2Basis p 6 + ρ • v2Basis p 7 + pQ • v2Basis p 8 +
      pS • v2Basis p 9 + pX • v2Basis p 10 + T_drop p * R + Y * R := by
    rw [v2b6, v2b7, v2b8, v2b9, v2b10]
    dsimp [M, M_B_poly, R, Y, ψe]
    unfold eplusPoly
    simp only [poly_smul, map_one]
    ring
  obtain ⟨hR_cap, hR_7⟩ := H_add_L_mul_L0_sub_T_cap_no7 p lQ lS lX
  have hY_cap : HasCap 8 Y :=
    hasCap_add (hasCap_C_mul _ (hasCap_H p)) (hasCap_mono (by decide) (hasCap_eplus pQ pS pX))
  have hY_7 : Y.coeff 7 = 0 := by
    dsimp only [Y, ψe]; rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, coeff_H_7, mul_zero, zero_add]
    exact hasCap_eplus pQ pS pX 7 (by decide)
  have hYR_zero : upperSixTest p (Y * R) = 0 :=
    upperSixTest_of_hasCap16_no15 p (hasCap_mul hY_cap hR_cap) (no7_mul_row15 hY_cap hY_7 hR_cap hR_7)
  have hv2_part : upperSixTest p ((1 : ℝ) • v2Basis p 6 + ρ • v2Basis p 7 + pQ • v2Basis p 8 +
      pS • v2Basis p 9 + pX • v2Basis p 10) = 0 := by
    apply upperSixTest_vanishes_on_V2
    rw [v2_eq_span_v2Basis]
    have hb : ∀ idx : Fin 17, v2Basis p idx ∈ Submodule.span ℝ (Set.range (v2Basis p)) :=
      fun idx => Submodule.subset_span ⟨idx, rfl⟩
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (hb 6)) (Submodule.smul_mem _ _ (hb 7)))
      (Submodule.smul_mem _ _ (hb 8))) (Submodule.smul_mem _ _ (hb 9)))
      (Submodule.smul_mem _ _ (hb 10))
  have hu_ML0 : upperSixTest p (M * L0_drop p) = upperSixTest p (T_drop p * R) := by
    rw [hid_106, map_add, map_add, hv2_part, hYR_zero, zero_add, add_zero]
  change wQ • upperSixTest p (M * L0_drop p) = 0 at hzero
  rw [hu_ML0] at hzero
  obtain ⟨h18, h17, h15⟩ := upperSixTest_T_mul_deg8_no7 p hR_cap hR_7
  by_contra hwQ_ne
  have hwQ_ns : wQ ≠ 0 := fun h => hwQ_ne (by rw [h, zero_smul])
  have hTR0 : ∀ i : Fin 6, upperSixTest p (T_drop p * R) i = 0 := by
    intro i
    have hi := congrFun hzero i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left hwQ_ns
  have hk0 : pi8653 p R 0 = 0 := by rw [← h18, hTR0 3]
  have hk1 : pi8653 p R 1 = 0 := by rw [← h17, hTR0 4]
  have hk2 : pi8653 p R 2 = 0 := by
    have h5 := hTR0 5
    rw [h5, hk0, hk1] at h15
    linarith only [h15]
  apply hK
  ext i; revert i; exact forall_fin3 hk0 hk1 hk2

theorem B_mul_mod_V2_injective (p : PrefixParams) {ρ : ℝ} {ψ L : ℝ[X]}
    (hψ : ψ ∈ EPlus_sub) (hL : L ∈ EPlus_sub)
    (hK : K_drop p L ≠ 0)
    {w : ℝ[X]} (hw : w ∈ V8Plus_sub p)
    (hmem : M_B_poly p ρ ψ L * w ∈ V2_sub p) :
    w = 0 :=
  B_upperSix_mul_injective p hψ hL hK hw (upperSixTest_vanishes_on_V2 p hmem)

/-! ### B-seam multiplication injectivity & `X³ L₀ ∉ V²` witness (DROP-B §3 & DROP-UNION §1) -/

/-- DROP-B §3 lines 229–231:
When `D₀ ≠ 0`, `X³ * L₀` (which has leading degree `7`) does not belong to `V²`, providing an
explicit witness that `v * L₀ ∉ V²` holds generically for `v ∈ ⟨X⁶, X⁵, X³⟩`. -/
theorem X3_mul_L0_not_mem_V2 (p : PrefixParams) (hD0 : p.D0_drop ≠ 0) :
    (X ^ 3 : ℝ[X]) * L0_drop p ∉ V2_sub p := by
  rw [v2_eq_span_v2Basis]
  intro hmem
  have hgen : ∀ P ∈ Submodule.span ℝ (Set.range (v2Basis p)),
      ∃ c : Fin 17 → ℝ, ∑ i : Fin 17, c i • v2Basis p i = P := by
    intro P hP
    induction hP using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨k, rfl⟩
      refine ⟨fun i => if i = k then 1 else 0, ?_⟩
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik; simp [hik]
      · intro hnot; exact (hnot (Finset.mem_univ k)).elim
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ ihx ihy =>
      rcases ihx with ⟨cx, hcx⟩; rcases ihy with ⟨cy, hcy⟩
      refine ⟨cx + cy, ?_⟩
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hcx, hcy]
    | smul a x _ ihx =>
      rcases ihx with ⟨cx, hcx⟩
      refine ⟨a • cx, ?_⟩
      rw [← hcx, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, mul_smul]
  obtain ⟨c, hc⟩ := hgen _ hmem
  have hX3L0_cap : HasCap 7 ((X ^ 3 : ℝ[X]) * L0_drop p) :=
    hasCap_mul (hasCap_X_pow 3) (hasCap_L0 p)
  have habove7 : ∀ r : ℕ, 7 < r → (∑ i : Fin 17, c i • v2Basis p i).coeff r = 0 := by
    intro r hr; rw [hc]; exact hX3L0_cap r hr
  obtain ⟨hc6, hc7, hc8, hc9, hc10, hc11, hc5, hc12, hc13, hc4⟩ :=
    v2Basis_high_zero_of_above7 p hD0 c habove7
  obtain ⟨h0c, h1c, h2c, h3c, _, _, _, _, _, _, _, _, _, _, h14c, h15c, h16c⟩ := v2Basis_cap p
  have hlhs7 : (∑ i : Fin 17, c i • v2Basis p i).coeff 7 = 0 := by
    rw [coeff_sum_finset]
    refine Finset.sum_eq_zero fun i hmem => ?_
    clear hmem; revert i; refine forall_fin17 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [poly_coeff_smul]
    · rw [h0c 7 (by decide), mul_zero]
    · rw [h1c 7 (by decide), mul_zero]
    · rw [h2c 7 (by decide), mul_zero]
    · rw [h3c 7 (by decide), mul_zero]
    · rw [hc4, zero_mul]
    · rw [hc5, zero_mul]
    · rw [hc6, zero_mul]
    · rw [hc7, zero_mul]
    · rw [hc8, zero_mul]
    · rw [hc9, zero_mul]
    · rw [hc10, zero_mul]
    · rw [hc11, zero_mul]
    · rw [hc12, zero_mul]
    · rw [hc13, zero_mul]
    · rw [h14c 7 (by decide), mul_zero]
    · rw [h15c 7 (by decide), mul_zero]
    · rw [h16c 7 (by decide), mul_zero]
  have hrhs7 : ((X ^ 3 : ℝ[X]) * L0_drop p).coeff 7 = 1 := by
    change ((X ^ 3 : ℝ[X]) * L0_drop p).coeff (3 + 4) = 1
    rw [coeff_top_mul (hasCap_X_pow 3) (hasCap_L0 p)]
    unfold L0_drop Q_poly S_poly
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X]
    norm_num
  rw [hc] at hlhs7
  linarith only [hlhs7, hrhs7]

/-- Fifth gate on the B seam `τ = 0` (DROP-B §3 eq. (4)):
`M_seam = (T + ρ H + ψ₀)(H + L_*) + v` where `K(L_*) = 0` (`(H + L_*) L₀ - T ∈ V₈`). -/
def M_B_seam_poly (p : PrefixParams) (ρ : ℝ) (ψ₀ L_star v : ℝ[X]) : ℝ[X] :=
  (T_drop p + C ρ * H_drop p + ψ₀) * (H_drop p + L_star) + v

/-- DROP-B §3 lines 223–231:
On the B seam (`K(L_*) = 0`), for any `v` with `HasCap 6 v` and `v * L₀ ∉ V²`
(e.g. `v = X³` by `X3_mul_L0_not_mem_V2`), multiplication `w ↦ M_seam * w mod V²`
is injective on `V₈⁺`. -/
theorem B_seam_mul_mod_V2_injective (p : PrefixParams) {ρ : ℝ} {ψ₀ L_star v : ℝ[X]}
    (hψ₀ : ψ₀ ∈ EPlus_sub) (hLs : L_star ∈ EPlus_sub)
    (hK_zero : K_drop p L_star = 0)
    (hv_cap : HasCap 6 v) (hv_not_V2 : v * L0_drop p ∉ V2_sub p)
    {w : ℝ[X]} (hw : w ∈ V8Plus_sub p)
    (hmem : M_B_seam_poly p ρ ψ₀ L_star v * w ∈ V2_sub p) :
    w = 0 := by
  have hu6 : upperSixTest p (M_B_seam_poly p ρ ψ₀ L_star v * w) = 0 :=
    upperSixTest_vanishes_on_V2 p hmem
  rcases (mem_EPlus_iff ψ₀).mp hψ₀ with ⟨pQ, pS, pX, rfl⟩
  rcases (mem_EPlus_iff L_star).mp hLs with ⟨lQ, lS, lX, rfl⟩
  rcases (mem_V8Plus_iff p w).mp hw with ⟨wH, wQ, wS, wX, rfl⟩
  have hvw_cap : HasCap 14 (v * (C wH * H_drop p + eplusPoly wQ wS wX)) :=
    hasCap_mul hv_cap
      (hasCap_add (hasCap_C_mul _ (hasCap_H p)) (hasCap_mono (by decide) (hasCap_eplus wQ wS wX)))
  have hvw_u6 : upperSixTest p (v * (C wH * H_drop p + eplusPoly wQ wS wX)) = 0 :=
    upperSixTest_of_hasCap16_no15 p (hasCap_mono (by decide) hvw_cap) (hvw_cap 15 (by decide))
  have hMB_u6 : upperSixTest p
      (M_B_poly p ρ (eplusPoly pQ pS pX) (eplusPoly lQ lS lX) *
        (C wH * H_drop p + eplusPoly wQ wS wX)) = 0 := by
    have hsplit : M_B_seam_poly p ρ (eplusPoly pQ pS pX) (eplusPoly lQ lS lX) v *
        (C wH * H_drop p + eplusPoly wQ wS wX) =
      M_B_poly p ρ (eplusPoly pQ pS pX) (eplusPoly lQ lS lX) *
        (C wH * H_drop p + eplusPoly wQ wS wX) +
      v * (C wH * H_drop p + eplusPoly wQ wS wX) := by
      unfold M_B_seam_poly M_B_poly; ring
    rw [hsplit, map_add, hvw_u6, add_zero] at hu6
    exact hu6
  obtain ⟨hR_cap, hR_7⟩ := H_add_L_mul_L0_sub_T_cap_no7 p lQ lS lX
  obtain ⟨c8, c4, c2, c1, c0, hR_decomp⟩ := decomp_deg8_no7 p hR_cap hR_7
  have hK0_0 : pi8653 p ((H_drop p + eplusPoly lQ lS lX) * L0_drop p - T_drop p) 0 = 0 :=
    congrFun hK_zero 0
  have hK0_1 : pi8653 p ((H_drop p + eplusPoly lQ lS lX) * L0_drop p - T_drop p) 1 = 0 :=
    congrFun hK_zero 1
  have hK0_2 : pi8653 p ((H_drop p + eplusPoly lQ lS lX) * L0_drop p - T_drop p) 2 = 0 :=
    congrFun hK_zero 2
  rw [hK0_0, hK0_1, hK0_2] at hR_decomp
  simp only [map_zero, zero_mul, add_zero] at hR_decomp
  have hML0_V2 : M_B_poly p ρ (eplusPoly pQ pS pX) (eplusPoly lQ lS lX) * L0_drop p ∈ V2_sub p := by
    let R := (H_drop p + eplusPoly lQ lS lX) * L0_drop p - T_drop p
    have hv : ∀ i : Fin 6, vBasis p i ∈ V_sub p := fun i => Submodule.subset_span ⟨i, rfl⟩
    have hR_V : R ∈ V_sub p := by
      change (H_drop p + eplusPoly lQ lS lX) * L0_drop p - T_drop p ∈ V_sub p
      rw [hR_decomp]
      have h_4 : C c8 * H_drop p ∈ V_sub p := by rw [← poly_smul, ← vb4]; exact Submodule.smul_mem _ c8 (hv 4)
      have h_3 : C c4 * Q_poly ∈ V_sub p := by rw [← poly_smul, ← vb3]; exact Submodule.smul_mem _ c4 (hv 3)
      have h_2 : C c2 * S_poly ∈ V_sub p := by rw [← poly_smul, ← vb2]; exact Submodule.smul_mem _ c2 (hv 2)
      have h_1 : C c1 * X ∈ V_sub p := by rw [← poly_smul, ← vb1]; exact Submodule.smul_mem _ c1 (hv 1)
      have h_0 : C c0 ∈ V_sub p := by
        have := Submodule.smul_mem _ c0 (hv 0)
        rwa [vb0, poly_smul, mul_one] at this
      exact Submodule.add_mem _ h_4
        (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ h_3 h_2) h_1) h_0)
    have hTY_V : T_drop p + C ρ * H_drop p + eplusPoly pQ pS pX ∈ V_sub p := by
      have h5 : T_drop p ∈ V_sub p := hv 5
      have h4 : C ρ * H_drop p ∈ V_sub p := by rw [← poly_smul, ← vb4]; exact Submodule.smul_mem _ ρ (hv 4)
      have h3 : C pQ * Q_poly ∈ V_sub p := by rw [← poly_smul, ← vb3]; exact Submodule.smul_mem _ pQ (hv 3)
      have h2 : C pS * S_poly ∈ V_sub p := by rw [← poly_smul, ← vb2]; exact Submodule.smul_mem _ pS (hv 2)
      have h1 : C pX * X ∈ V_sub p := by rw [← poly_smul, ← vb1]; exact Submodule.smul_mem _ pX (hv 1)
      unfold eplusPoly
      exact Submodule.add_mem _ (Submodule.add_mem _ h5 h4)
        (Submodule.add_mem _ (Submodule.add_mem _ h3 h2) h1)
    have hTR_V : T_drop p + R ∈ V_sub p := Submodule.add_mem _ (hv 5) hR_V
    have hid : M_B_poly p ρ (eplusPoly pQ pS pX) (eplusPoly lQ lS lX) * L0_drop p =
        (T_drop p + C ρ * H_drop p + eplusPoly pQ pS pX) * (T_drop p + R) := by
      dsimp [M_B_poly, R]; ring
    rw [hid]
    exact Submodule.subset_span ⟨_, hTY_V, _, hTR_V, rfl⟩
  let w' := C wH * H_drop p + eplusPoly 0 (wS - p.delta * wQ) (wX - p.eps * wQ)
  have hw'_eq : C wH * H_drop p + eplusPoly wQ wS wX = w' + wQ • L0_drop p := by
    dsimp [w']; unfold eplusPoly L0_drop; simp only [poly_smul, map_sub, map_mul, map_zero]
    ring
  have hw'_u6 : upperSixTest p
      (M_B_poly p ρ (eplusPoly pQ pS pX) (eplusPoly lQ lS lX) * w') = 0 := by
    rw [hw'_eq, mul_add, map_add, mul_smul_comm, map_smul,
      upperSixTest_vanishes_on_V2 p hML0_V2, smul_zero, add_zero] at hMB_u6
    exact hMB_u6
  have hwH0 : wH = 0 := by
    have h0 := congrFun hw'_u6 0
    simp only [Pi.zero_apply] at h0
    let M := M_B_poly p ρ (eplusPoly pQ pS pX) (eplusPoly lQ lS lX)
    have hM_cap : HasCap 20 M :=
      hasCap_mul
        (hasCap_add (hasCap_add (hasCap_T p) (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_H p))))
          (hasCap_mono (by decide) (hasCap_eplus pQ pS pX)))
        (hasCap_add (hasCap_H p) (hasCap_mono (by decide) (hasCap_eplus lQ lS lX)))
    have hM_20 : M.coeff 20 = 1 := by
      change ((T_drop p + C ρ * H_drop p + eplusPoly pQ pS pX) * (H_drop p + eplusPoly lQ lS lX)).coeff (12 + 8) = 1
      rw [coeff_top_mul
        (hasCap_add (hasCap_add (hasCap_T p) (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_H p))))
          (hasCap_mono (by decide) (hasCap_eplus pQ pS pX)))
        (hasCap_add (hasCap_H p) (hasCap_mono (by decide) (hasCap_eplus lQ lS lX)))]
      have h1 : (T_drop p + C ρ * H_drop p + eplusPoly pQ pS pX).coeff 12 = 1 := by
        rw [Polynomial.coeff_add, Polynomial.coeff_add, coeff_T_12, Polynomial.coeff_C_mul, hasCap_H p 12 (by decide),
          hasCap_eplus pQ pS pX 12 (by decide)]; ring
      have h2 : (H_drop p + eplusPoly lQ lS lX).coeff 8 = 1 := by
        rw [Polynomial.coeff_add, coeff_H_8, hasCap_eplus lQ lS lX 8 (by decide), add_zero]
      rw [h1, h2, mul_one]
    have hrest24 : HasCap 24 (M * eplusPoly 0 (wS - p.delta * wQ) (wX - p.eps * wQ)) :=
      hasCap_mul hM_cap (hasCap_eplus 0 _ _)
    have hT2_28 : (T_drop p ^ 2).coeff 28 = 0 := by
      rw [sq]; exact hasCap_mul (hasCap_T p) (hasCap_T p) 28 (by decide)
    have hTH_28 : (T_drop p * H_drop p).coeff 28 = 0 :=
      hasCap_mul (hasCap_T p) (hasCap_H p) 28 (by decide)
    change upperSixTest p (M * w') 0 = 0 at h0
    rw [upperSixTest_apply] at h0; simp only [show upperSixRows 0 = 28 from rfl] at h0
    rw [hT2_28, hTH_28, mul_zero, mul_zero, sub_zero, sub_zero] at h0
    have hsplit : M * w' = C wH * (M * H_drop p) + M * eplusPoly 0 (wS - p.delta * wQ) (wX - p.eps * wQ) := by
      dsimp [w']; ring
    rw [hsplit, Polynomial.coeff_add, hrest24 28 (by decide), add_zero, Polynomial.coeff_C_mul] at h0
    have hMH_28 : (M * H_drop p).coeff 28 = 1 := by
      change (M * H_drop p).coeff (20 + 8) = 1
      rw [coeff_top_mul hM_cap (hasCap_H p), hM_20, coeff_H_8, mul_one]
    rw [hMH_28, mul_one] at h0
    exact h0
  let s' := wS - p.delta * wQ
  let x' := wX - p.eps * wQ
  have hw'_sx : w' = C s' * S_poly + C x' * X := by
    dsimp [w', s', x']; rw [hwH0]; unfold eplusPoly; simp
  rw [hw'_sx] at hw'_u6
  have hsx_cap2 : HasCap 2 (C s' * S_poly + C x' * X) :=
    hasCap_add (hasCap_C_mul _ hasCap_S) (hasCap_mono (by decide) (hasCap_C_mul _ hasCap_X))
  have hMw'_cap22 : HasCap 22
      (M_B_poly p ρ (eplusPoly pQ pS pX) (eplusPoly lQ lS lX) * (C s' * S_poly + C x' * X)) :=
    hasCap_mul
      (hasCap_mul
        (hasCap_add (hasCap_add (hasCap_T p) (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_H p))))
          (hasCap_mono (by decide) (hasCap_eplus pQ pS pX)))
        (hasCap_add (hasCap_H p) (hasCap_mono (by decide) (hasCap_eplus lQ lS lX))))
      hsx_cap2
  have hrem19 : HasCap 19
      (M_B_poly p ρ (eplusPoly pQ pS pX) (eplusPoly lQ lS lX) * (C s' * S_poly + C x' * X) -
        (C s' * X ^ 22 + C x' * X ^ 21 + C ((p.d0 + p.h) * s') * X ^ 20)) := by
    have h1 : M_B_poly p ρ (eplusPoly pQ pS pX) (eplusPoly lQ lS lX) * (C s' * S_poly + C x' * X) -
        T_drop p * H_drop p * (C s' * S_poly + C x' * X) =
        (T_drop p * eplusPoly lQ lS lX +
          (C ρ * H_drop p + eplusPoly pQ pS pX) * (H_drop p + eplusPoly lQ lS lX)) *
          (C s' * S_poly + C x' * X) := by
      unfold M_B_poly; ring
    have hcap1 : HasCap 18
        (M_B_poly p ρ (eplusPoly pQ pS pX) (eplusPoly lQ lS lX) * (C s' * S_poly + C x' * X) -
          T_drop p * H_drop p * (C s' * S_poly + C x' * X)) := by
      rw [h1]
      refine hasCap_mul ?_ hsx_cap2
      refine hasCap_add (hasCap_mul (hasCap_T p) (hasCap_eplus lQ lS lX)) ?_
      exact hasCap_mul
        (hasCap_add (hasCap_C_mul _ (hasCap_H p)) (hasCap_mono (by decide) (hasCap_eplus pQ pS pX)))
        (hasCap_add (hasCap_H p) (hasCap_mono (by decide) (hasCap_eplus lQ lS lX)))
    have hcap2 : HasCap 19
        (T_drop p * H_drop p * (C s' * S_poly + C x' * X) -
          (C s' * X ^ 22 + C x' * X ^ 21 + C ((p.d0 + p.h) * s') * X ^ 20)) := by
      have heq2 : T_drop p * H_drop p * (C s' * S_poly + C x' * X) -
          (C s' * X ^ 22 + C x' * X ^ 21 + C ((p.d0 + p.h) * s') * X ^ 20) =
          (T_drop p * H_drop p - (X ^ 20 + C (p.d0 + p.h) * X ^ 18)) * (C s' * S_poly + C x' * X) +
          C ((p.d0 + p.h) * x') * X ^ 19 := by
        unfold S_poly; simp only [map_add, map_mul]; ring
      rw [heq2]
      refine hasCap_add (hasCap_mul ?_ hsx_cap2) (hasCap_C_mul _ (hasCap_X_pow 19))
      have hTH_rem17 : T_drop p * H_drop p - (X ^ 20 + C (p.d0 + p.h) * X ^ 18) =
          C (p.f + p.B) * X ^ 17 + C (p.d0 * p.h) * X ^ 16 +
          C (p.g + p.f * p.h + p.d0 * p.B + p.chi) * X ^ 15 +
          C (p.t6 + p.f * p.B) * X ^ 14 + C (p.t5 + p.g * p.h + p.d0 * p.chi) * X ^ 13 +
          C (p.g * p.B + p.t6 * p.h + p.f * p.chi) * X ^ 12 +
          C (p.t3 + p.t6 * p.B + p.t5 * p.h) * X ^ 11 +
          C (p.t5 * p.B + p.g * p.chi) * X ^ 10 +
          C (p.t3 * p.h + p.t6 * p.chi) * X ^ 9 +
          C (p.t3 * p.B + p.t5 * p.chi) * X ^ 8 +
          C (p.t3 * p.chi) * X ^ 6 := by
        unfold T_drop H_drop; simp only [map_add, map_mul]; ring
      rw [hTH_rem17]
      repeat (first
        | refine hasCap_add ?_ ?_
        | exact hasCap_C_mul _ (hasCap_X_pow 17)
        | exact hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_X_pow _)))
    have hsplit_tot :
        M_B_poly p ρ (eplusPoly pQ pS pX) (eplusPoly lQ lS lX) * (C s' * S_poly + C x' * X) -
          (C s' * X ^ 22 + C x' * X ^ 21 + C ((p.d0 + p.h) * s') * X ^ 20) =
        (M_B_poly p ρ (eplusPoly pQ pS pX) (eplusPoly lQ lS lX) * (C s' * S_poly + C x' * X) -
          T_drop p * H_drop p * (C s' * S_poly + C x' * X)) +
        (T_drop p * H_drop p * (C s' * S_poly + C x' * X) -
          (C s' * X ^ 22 + C x' * X ^ 21 + C ((p.d0 + p.h) * s') * X ^ 20)) := by ring
    rw [hsplit_tot]
    exact hasCap_add (hasCap_mono (by decide) hcap1) hcap2
  have hTH_22 : (T_drop p * H_drop p).coeff 22 = 0 :=
    hasCap_mul (hasCap_T p) (hasCap_H p) 22 (by decide)
  have hTH_21 : (T_drop p * H_drop p).coeff 21 = 0 :=
    hasCap_mul (hasCap_T p) (hasCap_H p) 21 (by decide)
  have hs'0 : s' = 0 := by
    have h1 := congrFun hw'_u6 1; simp only [Pi.zero_apply] at h1
    rw [upperSixTest_apply] at h1; simp only [show upperSixRows 1 = 22 from rfl] at h1
    rw [hMw'_cap22 24 (by decide), hTH_22, zero_mul, mul_zero, sub_zero, sub_zero] at h1
    have hc22 := sub_eq_zero.mp (show (_ : ℝ) - _ = 0 by rw [← Polynomial.coeff_sub]; exact hrem19 22 (by decide))
    rw [hc22] at h1
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at h1
    norm_num at h1; exact h1
  have hx'0 : x' = 0 := by
    have h2 := congrFun hw'_u6 2; simp only [Pi.zero_apply] at h2
    rw [upperSixTest_apply] at h2; simp only [show upperSixRows 2 = 21 from rfl] at h2
    rw [hMw'_cap22 24 (by decide), hTH_21, zero_mul, mul_zero, sub_zero, sub_zero] at h2
    have hc21 := sub_eq_zero.mp (show (_ : ℝ) - _ = 0 by rw [← Polynomial.coeff_sub]; exact hrem19 21 (by decide))
    rw [hc21] at h2
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at h2
    norm_num at h2; exact h2
  have hw'_zero : w' = 0 := by rw [hw'_sx, hs'0, hx'0]; simp
  rw [hw'_eq, hw'_zero, zero_add] at hmem ⊢
  have hseam_L0 : M_B_seam_poly p ρ (eplusPoly pQ pS pX) (eplusPoly lQ lS lX) v *
      (wQ • L0_drop p) =
      wQ • (M_B_poly p ρ (eplusPoly pQ pS pX) (eplusPoly lQ lS lX) * L0_drop p) +
      wQ • (v * L0_drop p) := by
    unfold M_B_seam_poly M_B_poly
    simp only [poly_smul]; ring
  rw [hseam_L0] at hmem
  have hvL0_smul : wQ • (v * L0_drop p) ∈ V2_sub p := by
    have := Submodule.sub_mem _ hmem (Submodule.smul_mem _ wQ hML0_V2)
    simpa using this
  by_cases hwQ : wQ = 0
  · rw [hwQ, zero_smul]
  · exfalso
    apply hv_not_V2
    have := Submodule.smul_mem _ wQ⁻¹ hvL0_smul
    rwa [inv_smul_smul₀ hwQ] at this

/-! ### Sequential pivot-collapse exclusion & lower-to-higher pivot exclusion
(DROP-FLAG §6 eq. (6), DROP-UNION §1 eq. (1) & lines 65–67) -/

/-- The unit Euclidean sphere `{x ∈ E32 | normSq33 x = 1}` in `Π₃₂ ≅ ℝ³³` is compact. -/
theorem isCompact_unitSphere33 : IsCompact {x : E32 | normSq33 x = 1} := by
  have hclosed : IsClosed {x : E32 | normSq33 x = 1} :=
    isClosed_eq (cont_dot33 continuous_id continuous_id) continuous_const
  have hsub : {x : E32 | normSq33 x = 1} ⊆ Metric.closedBall (0 : E32) 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro k
    have hk_sq : x k * x k ≤ normSq33 x := by
      unfold normSq33 dot33
      exact Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ k)
    rw [hx] at hk_sq
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
    simpa [sq] using hk_sq
  exact (isCompact_closedBall (0 : E32) 1).of_isClosed_subset hclosed hsub

lemma e32_eq_sum_ebasis (x : E32) : x = ∑ k : Fin 33, x k • ebasis k := by
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp [ebasis]
  · intro k _ hkj; simp [ebasis, Ne.symm hkj]
  · intro hnot; exact (hnot (Finset.mem_univ j)).elim
  -- Wait: let's check if Finset.sum_eq_single leaves main goal or closes it:
  -- x j = ebasis j j * x j is NOT rfl (ebasis j j is `if j = j then 1 else 0`), so 3 goals!

private lemma tendsto_sum_finset {α ι : Type*} (l : Filter α) (s : Finset ι)
    {f : ι → α → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a => ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert j s hjs ih =>
    have heq : (fun a => ∑ i ∈ insert j s, f i a) = (fun a => f j a + ∑ i ∈ s, f i a) := by
      funext a; exact Finset.sum_insert hjs
    rw [heq, Finset.sum_insert hjs]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- DROP-FLAG §6 eq. (6) & DROP-UNION §1 eq. (1) (Sequential pivot-collapse exclusion):
Suppose a sequence of higher-pivot programs with leading coefficient `c_n → 0`, bounded degree-32
vectors `Y_n`, and partner vectors `L_n` with `‖L_n‖ ≥ 1` satisfies `c_n Y_n - M'_n L_n ∈ V_n²`,
witnessed by a converging sequence of continuous linear `V_n²`-annihilators `ann_n → ann_lim`
(such as `upperSixTest` across `D₀ = 0`, or quotient projection modulo `V_n²` when `dim V_n² = 17`).
If every subsequential unit limit `u_lim` of `L_n / ‖L_n‖` lies in a limit partner set `W_lim` on
which `x ↦ ann_lim (mulOp_lim x)` has trivial kernel `{0}`, then `False`. -/
theorem pivot_collapse_exclusion {r : ℕ}
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0))
    {Y : ℕ → E32} {B_Y : ℝ} (hY : ∀ n k, |Y n k| ≤ B_Y)
    {L : ℕ → E32} (hL_norm : ∀ n, 1 ≤ normSq33 (L n))
    {W_lim : Set E32}
    (hL_lim : ∀ (φ : ℕ → ℕ) (u_lim : E32), StrictMono φ →
      Tendsto (fun m => (norm33 (L (φ m)))⁻¹ • L (φ m)) atTop (𝓝 u_lim) → u_lim ∈ W_lim)
    {ann : ℕ → E32 →ₗ[ℝ] (Fin r → ℝ)} {ann_lim : E32 →ₗ[ℝ] (Fin r → ℝ)}
    (hann : ∀ k : Fin 33, Tendsto (fun n => ann n (ebasis k)) atTop (𝓝 (ann_lim (ebasis k))))
    {mulOp : ℕ → E32 →ₗ[ℝ] E32} {mulOp_lim : E32 →ₗ[ℝ] E32}
    (hmul : ∀ k : Fin 33, Tendsto (fun n => mulOp n (ebasis k)) atTop (𝓝 (mulOp_lim (ebasis k))))
    (hrel : ∀ n, ann n (c n • Y n - mulOp n (L n)) = 0)
    (hinj : ∀ x ∈ W_lim, ann_lim (mulOp_lim x) = 0 → x = 0) :
    False := by
  let u : ℕ → E32 := fun n => (norm33 (L n))⁻¹ • L n
  have hnorm_ge1 : ∀ n, 1 ≤ norm33 (L n) := by
    intro n
    unfold norm33
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (hL_norm n)
  have hu_sphere : ∀ n, u n ∈ {x : E32 | normSq33 x = 1} := by
    intro n
    have hpos : 0 < norm33 (L n) := lt_of_lt_of_le zero_lt_one (hnorm_ge1 n)
    show normSq33 ((norm33 (L n))⁻¹ • L n) = 1
    unfold normSq33
    rw [dot33_smul_left, dot33_smul_right, ← mul_assoc]
    change (norm33 (L n))⁻¹ * (norm33 (L n))⁻¹ * normSq33 (L n) = 1
    have hsq : norm33 (L n) ^ 2 = normSq33 (L n) :=
      Real.sq_sqrt (zero_le_one.trans (hL_norm n))
    field_simp [hpos.ne']
    exact hsq.symm
  obtain ⟨u_lim, hu_lim_mem, φ, hφ_mono, hu_tendsto⟩ :=
    isCompact_unitSphere33.tendsto_subseq hu_sphere
  have hu_W : u_lim ∈ W_lim := hL_lim φ u_lim hφ_mono hu_tendsto
  let s : ℕ → ℝ := fun m => c (φ m) * (norm33 (L (φ m)))⁻¹
  have hs_zero : Tendsto s atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hcφ : Tendsto (c ∘ φ) atTop (𝓝 0) := hc.comp hφ_mono.tendsto_atTop
    rw [Metric.tendsto_atTop] at hcφ
    obtain ⟨N, hN⟩ := hcφ ε hε
    refine ⟨N, fun m hm => ?_⟩
    have hcm := hN m hm
    rw [Real.dist_eq, sub_zero] at hcm ⊢
    dsimp [s, Function.comp] at hcm ⊢
    rw [abs_mul, abs_inv]
    have hn1 := hnorm_ge1 (φ m)
    have hinv_le : |norm33 (L (φ m))|⁻¹ ≤ 1 := by
      rw [abs_of_pos (lt_of_lt_of_le zero_lt_one hn1)]
      exact inv_le_one_of_one_le₀ hn1
    calc |c (φ m)| * |norm33 (L (φ m))|⁻¹ ≤ |c (φ m)| * 1 :=
        mul_le_mul_of_nonneg_left hinv_le (abs_nonneg _)
      _ = |c (φ m)| := mul_one _
      _ < ε := hcm
  have hsY_zero : Tendsto (fun m => s m • Y (φ m)) atTop (𝓝 (0 : E32)) := by
    rw [tendsto_pi_nhds]
    intro k
    have hB_nn : 0 ≤ B_Y := (abs_nonneg _).trans (hY 0 k)
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hs_m := Metric.tendsto_atTop.mp hs_zero (ε / (B_Y + 1))
      (div_pos hε (by linarith only [hB_nn]))
    obtain ⟨N, hN⟩ := hs_m
    refine ⟨N, fun m hm => ?_⟩
    have hsm := hN m hm
    rw [Real.dist_eq, sub_zero] at hsm
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Real.dist_eq, sub_zero, abs_mul]
    calc |s m| * |Y (φ m) k| ≤ |s m| * B_Y :=
        mul_le_mul_of_nonneg_left (hY (φ m) k) (abs_nonneg _)
      _ ≤ |s m| * (B_Y + 1) :=
        mul_le_mul_of_nonneg_left (by linarith only []) (abs_nonneg _)
      _ < (ε / (B_Y + 1)) * (B_Y + 1) :=
        mul_lt_mul_of_pos_right hsm (by linarith only [hB_nn])
      _ = ε := div_mul_cancel₀ ε (by linarith only [hB_nn])
  have hmul_tendsto : Tendsto (fun m => mulOp (φ m) (u (φ m))) atTop (𝓝 (mulOp_lim u_lim)) := by
    have heq : (fun m => mulOp (φ m) (u (φ m))) =
        (fun m => ∑ k : Fin 33, u (φ m) k • mulOp (φ m) (ebasis k)) := by
      funext m
      conv_lhs => rw [e32_eq_sum_ebasis (u (φ m))]
      simp only [map_sum, map_smul]
    have hlim_eq : mulOp_lim u_lim = ∑ k : Fin 33, u_lim k • mulOp_lim (ebasis k) := by
      conv_lhs => rw [e32_eq_sum_ebasis u_lim]
      simp only [map_sum, map_smul]
    rw [heq, hlim_eq, tendsto_pi_nhds]
    intro j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine tendsto_sum_finset atTop Finset.univ fun k _ => ?_
    have huk : Tendsto (fun m => u (φ m) k) atTop (𝓝 (u_lim k)) :=
      (tendsto_pi_nhds.mp hu_tendsto) k
    have hmk : Tendsto (fun m => mulOp (φ m) (ebasis k) j) atTop (𝓝 (mulOp_lim (ebasis k) j)) :=
      ((tendsto_pi_nhds.mp (hmul k)) j).comp hφ_mono.tendsto_atTop
    exact huk.mul hmk
  let diff_seq : ℕ → E32 := fun m => s m • Y (φ m) - mulOp (φ m) (u (φ m))
  have hdiff_tendsto : Tendsto diff_seq atTop (𝓝 (-mulOp_lim u_lim)) := by
    simpa [diff_seq] using hsY_zero.sub hmul_tendsto
  have hann_tendsto : Tendsto (fun m => ann (φ m) (diff_seq m)) atTop
      (𝓝 (ann_lim (-mulOp_lim u_lim))) := by
    have heq : (fun m => ann (φ m) (diff_seq m)) =
        (fun m => ∑ k : Fin 33, diff_seq m k • ann (φ m) (ebasis k)) := by
      funext m
      conv_lhs => rw [e32_eq_sum_ebasis (diff_seq m)]
      simp only [map_sum, map_smul]
    have hlim_eq : ann_lim (-mulOp_lim u_lim) =
        ∑ k : Fin 33, (-mulOp_lim u_lim) k • ann_lim (ebasis k) := by
      conv_lhs => rw [e32_eq_sum_ebasis (-mulOp_lim u_lim)]
      simp only [map_sum, map_smul]
    rw [heq, hlim_eq, tendsto_pi_nhds]
    intro j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine tendsto_sum_finset atTop Finset.univ fun k _ => ?_
    have hdk : Tendsto (fun m => diff_seq m k) atTop (𝓝 ((-mulOp_lim u_lim) k)) :=
      (tendsto_pi_nhds.mp hdiff_tendsto) k
    have hak : Tendsto (fun m => ann (φ m) (ebasis k) j) atTop (𝓝 (ann_lim (ebasis k) j)) :=
      ((tendsto_pi_nhds.mp (hann k)) j).comp hφ_mono.tendsto_atTop
    exact hdk.mul hak
  have hann_zero_seq : ∀ m, ann (φ m) (diff_seq m) = 0 := by
    intro m
    have hscale : diff_seq m = (norm33 (L (φ m)))⁻¹ • (c (φ m) • Y (φ m) - mulOp (φ m) (L (φ m))) := by
      dsimp [diff_seq, s, u]
      rw [smul_sub, smul_smul, mul_comm, ← LinearMap.map_smul]
    rw [hscale, map_smul, hrel (φ m), smul_zero]
  have hann_const0 : Tendsto (fun m => ann (φ m) (diff_seq m)) atTop (𝓝 0) := by
    simp_rw [hann_zero_seq]; exact tendsto_const_nhds
  have hlim0 : ann_lim (-mulOp_lim u_lim) = 0 :=
    tendsto_nhds_unique hann_tendsto hann_const0
  rw [map_neg, neg_eq_zero] at hlim0
  have hu_eq0 : u_lim = 0 := hinj u_lim hu_W hlim0
  have hnorm1 : normSq33 u_lim = 1 := hu_lim_mem
  rw [hu_eq0] at hnorm1
  have hnorm0 : normSq33 (0 : E32) = 0 := (normSq33_eq_zero_iff 0).mpr rfl
  linarith only [hnorm1, hnorm0]

/-- DROP-UNION §1 lines 65–67 (Lower-to-higher fifth-pivot exclusion):
If a sequence of old-space vectors `v_n ∈ Π_z` (`∀ k > z, v_n k = 0`) converges to `M_lim`,
then for every strictly higher degree `z' > z`, `M_lim z' = 0` (so a monic pivot `M_lim z' = 1`
cannot be approached from a lower fifth pivot `z < z'`). -/
theorem lower_pivot_cannot_reach_higher {z z' : Fin 33} (hzz' : z < z')
    {v_seq : ℕ → E32} (hcap : ∀ n, ∀ k : Fin 33, z < k → v_seq n k = 0)
    {M_lim : E32} (htend : Tendsto v_seq atTop (𝓝 M_lim)) :
    M_lim z' = 0 := by
  have hz'_tend : Tendsto (fun n => v_seq n z') atTop (𝓝 (M_lim z')) :=
    (tendsto_pi_nhds.mp htend) z'
  have hz'_zero : ∀ n, v_seq n z' = 0 := fun n => hcap n z' hzz'
  simp_rw [hz'_zero] at hz'_tend
  exact tendsto_nhds_unique hz'_tend tendsto_const_nhds

end
end MultiplicationBudget.DropUnion
