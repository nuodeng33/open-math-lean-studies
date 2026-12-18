/-
Round 3: the linear-algebra core of results_round3.md Theorem 5 (an improvement of Theorem 4 that
removes the log p loss). The progression P is replaced by a nonnegative weight w ≥ 1_P
(on paper: a Fejér-type majorant). The two analytic inputs are explicit hypotheses:
  (HD) ∑_z w(z) χ(x-z)² ≤ D            -- on paper D = 2(H+1) = ∑_z w(z);
  (HW) |∑_z w(z) χ(x-z) χ(x'-z)| ≤ W    -- on paper W = W**(H) = 2√2·√p·√((H+1)/H) + 2(H+1)/p (Weil + Cauchy–Schwarz/Parseval L¹ bound for ŵ; F0).
-/
import PaleyFrame.ProgressionPlus

open Complex Finset

namespace PaleyFrame

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {p : ℕ} [hp : Fact p.Prime]

/-- **Lemma 5.2 (weighted Schur test).** -/
lemma cross_sq_le_weighted (T P : Finset (ZMod p)) (w : ZMod p → ℝ) (hw0 : ∀ z, 0 ≤ w z)
    (hw1 : ∀ z ∈ P, 1 ≤ w z) (D W : ℝ) (hW0 : 0 ≤ W)
    (hD : ∀ x ∈ T, ∑ z, w z * (χr (x - z) * χr (x - z)) ≤ D)
    (hW : ∀ x ∈ T, ∀ x' ∈ T, x ≠ x' → |∑ z, w z * (χr (x - z) * χr (x' - z))| ≤ W)
    (h f : ZMod p → ℝ) :
    (cross T P h f) ^ 2 ≤ (D + ((T.card : ℝ) - 1) * W) * n2 T h * n2 P f := by
  set u : ZMod p → ℝ := fun z => ∑ x ∈ T, h x * χr (x - z) with hu
  have hc : cross T P h f = ∑ z ∈ P, u z * f z := by
    unfold cross; rw [Finset.sum_comm (s := T) (t := P)]; refine sum_congr rfl fun z _ => ?_
    rw [hu]; simp only [sum_mul]
  have hCS := sum_mul_sq_le_sq_mul_sq P u f
  have hPw : ∑ z ∈ P, u z ^ 2 ≤ ∑ z, w z * u z ^ 2 := by
    calc ∑ z ∈ P, u z ^ 2 ≤ ∑ z ∈ P, w z * u z ^ 2 :=
          sum_le_sum fun z hz => by nlinarith [hw1 z hz, sq_nonneg (u z)]
      _ ≤ ∑ z, w z * u z ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _)
            (fun z _ _ => mul_nonneg (hw0 z) (sq_nonneg _))
  have hU : ∑ z, w z * u z ^ 2 =
      ∑ x ∈ T, ∑ x' ∈ T, h x * h x' * ∑ z, w z * (χr (x - z) * χr (x' - z)) := by
    calc ∑ z, w z * u z ^ 2
        = ∑ z, ∑ x ∈ T, ∑ x' ∈ T, h x * h x' * (w z * (χr (x - z) * χr (x' - z))) := by
          refine sum_congr rfl fun z _ => ?_
          simp only [hu]
          rw [sq, sum_mul_sum, mul_sum]
          refine sum_congr rfl fun x _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun x' _ => by ring
      _ = ∑ x ∈ T, ∑ z, ∑ x' ∈ T, h x * h x' * (w z * (χr (x - z) * χr (x' - z))) :=
          Finset.sum_comm
      _ = ∑ x ∈ T, ∑ x' ∈ T, ∑ z, h x * h x' * (w z * (χr (x - z) * χr (x' - z))) :=
          sum_congr rfl fun x _ => Finset.sum_comm
      _ = _ := by simp only [mul_sum]
  have hbound : ∑ x ∈ T, ∑ x' ∈ T, h x * h x' * ∑ z, w z * (χr (x - z) * χr (x' - z)) ≤
      (D + ((T.card : ℝ) - 1) * W) * n2 T h := by
    have step1 : ∑ x ∈ T, ∑ x' ∈ T, h x * h x' * ∑ z, w z * (χr (x - z) * χr (x' - z)) ≤
        ∑ x ∈ T, ∑ x' ∈ T, (|h x| * |h x'| * W +
          (if x = x' then |h x| * |h x'| * (D - W) else 0)) := by
      refine sum_le_sum fun x hx => sum_le_sum fun x' hx' => ?_
      have hab : 0 ≤ |h x| * |h x'| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
      have e : h x * h x' * ∑ z, w z * (χr (x - z) * χr (x' - z)) ≤
          |h x| * |h x'| * |∑ z, w z * (χr (x - z) * χr (x' - z))| := by
        rw [← abs_mul, ← abs_mul]; exact le_abs_self _
      split_ifs with hxx
      · subst hxx
        have h1 := hD x hx
        have hsq : h x * h x = |h x| * |h x| := (abs_mul_abs_self _).symm
        rw [hsq]
        nlinarith
      · have := hW x hx x' hx' hxx
        nlinarith
    have step2 : ∑ x ∈ T, ∑ x' ∈ T, (|h x| * |h x'| * W +
        (if x = x' then |h x| * |h x'| * (D - W) else 0))
        = W * (∑ x ∈ T, |h x|) ^ 2 + (D - W) * n2 T h := by
      simp only [sum_add_distrib, sum_ite_eq, if_true, n2]
      rw [sq, sum_mul_sum, mul_sum, mul_sum]
      congr 1
      · refine sum_congr rfl fun x _ => ?_; rw [mul_sum]; refine sum_congr rfl fun y _ => ?_; ring
      · refine sum_congr rfl fun x hx => ?_; rw [if_pos hx, ← sq_abs (h x)]; ring
    have step3 : (∑ x ∈ T, |h x|) ^ 2 ≤ T.card * n2 T h := by
      have := sq_sum_le_card_mul_sum_sq (s := T) (f := fun x => |h x|)
      simpa [n2, sq_abs] using this
    rw [step2] at step1
    nlinarith [mul_le_mul_of_nonneg_left step3 hW0]
  rw [hc]
  calc (∑ z ∈ P, u z * f z) ^ 2 ≤ (∑ z ∈ P, u z ^ 2) * ∑ z ∈ P, f z ^ 2 := hCS
    _ ≤ ((D + ((T.card : ℝ) - 1) * W) * n2 T h) * n2 P f := by
        apply mul_le_mul_of_nonneg_right _ (n2_nonneg P f)
        calc ∑ z ∈ P, u z ^ 2 ≤ ∑ z, w z * u z ^ 2 := hPw
          _ = _ := hU
          _ ≤ _ := hbound
    _ = _ := by ring

/-- **Theorem 5, machine-checked assembly** (finite columns). S₀ is covered by blocks P j with
weights w j ≥ 1_{P j}; inputs H0 (diagonal bound on S₀), HD, HW as hypotheses.
With B = ∑_j (D j + |T| W) and Θ = max θ₀ |T| + √B < √p:
κ₂((Φ_p)_{S₀ ⊔ T}) ≤ √((1+Θ/√p)/(1-Θ/√p)). -/
theorem progression_plus_condLE_weighted (h4 : p % 4 = 1) (S0 T : Finset (ZMod p))
    (hd : Disjoint S0 T) {r : ℕ} (P : Fin r → Finset (ZMod p)) (σ : ZMod p → Fin r)
    (hσ : ∀ z ∈ S0, z ∈ P (σ z))
    (w : Fin r → ZMod p → ℝ) (hw0 : ∀ j z, 0 ≤ w j z) (hw1 : ∀ j, ∀ z ∈ P j, 1 ≤ w j z)
    (D : Fin r → ℝ) (hD0 : ∀ j, 0 ≤ D j) (W θ0 : ℝ) (hW0 : 0 ≤ W) (hθ0 : 0 ≤ θ0)
    (HD : ∀ j, ∀ x ∈ T, ∑ z, w j z * (χr (x - z) * χr (x - z)) ≤ D j)
    (HW : ∀ j, ∀ x ∈ T, ∀ x' ∈ T, x ≠ x' → |∑ z, w j z * (χr (x - z) * χr (x' - z))| ≤ W)
    (H0 : ∀ f, |Qf S0 f| ≤ θ0 * n2 S0 f)
    (hΘ : max θ0 T.card + Real.sqrt (∑ j, (D j + T.card * W)) < Real.sqrt p) :
    CondLE (colSub p ((S0 ∪ T).map Function.Embedding.some))
      (Real.sqrt ((1 + (max θ0 T.card + Real.sqrt (∑ j, (D j + T.card * W))) / Real.sqrt p) /
        (1 - (max θ0 T.card + Real.sqrt (∑ j, (D j + T.card * W))) / Real.sqrt p))) := by
  have hB0 : ∀ j, (0 : ℝ) ≤ D j + T.card * W := fun j => by
    have := hD0 j; positivity
  have hB : ∀ j (h f : ZMod p → ℝ), (cross T (P j) h f) ^ 2 ≤
      (D j + T.card * W) * n2 T h * n2 (P j) f := by
    intro j h f
    refine (cross_sq_le_weighted T (P j) (w j) (hw0 j) (hw1 j) (D j) W hW0 (HD j) (HW j) h f).trans ?_
    have : (D j + ((T.card : ℝ) - 1) * W) ≤ D j + T.card * W := by nlinarith
    have h1 := n2_nonneg T h; have h2 := n2_nonneg (P j) f
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this h1) h2
    linarith
  have HX : ∀ h f, |cross T S0 h f| ≤ Real.sqrt (∑ j, (D j + T.card * W)) *
      Real.sqrt (n2 T h) * Real.sqrt (n2 S0 f) :=
    fun h f => abs_cross_pieces T S0 P σ hσ _ hB0 hB h f
  apply condLE_of_real_form h4 (S0 ∪ T) _ (by positivity) hΘ
  intro f
  exact abs_Qf_union_le h4 S0 T hd θ0 _ hθ0 (Real.sqrt_nonneg _) H0 HX f

end PaleyFrame
