/-
Real quadratic forms of the Paley matrix A = (χ(x-y)) and the block-assembly argument of
results.md `4 (Lemmas 4.2, 4.3 and the assembly in Theorem 4), with the two number-theoretic
inputs (Weil-type correlation bound, progression bound) kept as explicit hypotheses.
-/
import PaleyFrame.Calibration

open Finset

namespace PaleyFrame

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {p : ℕ} [hp : Fact p.Prime]

/-- Real-valued Legendre symbol. -/
noncomputable def χr (a : ZMod p) : ℝ := (quadraticChar (ZMod p) a : ℝ)

lemma χr_symm (h4 : p % 4 = 1) (a b : ZMod p) : χr (a - b) = χr (b - a) := by
  unfold χr
  have hab : b - a = (-1) * (a - b) := by ring
  have h1 : quadraticChar (ZMod p) (-1) = 1 := by
    have := χ_neg_one (p := p) h4
    simp only [χ_apply] at this; exact_mod_cast this
  rw [hab, map_mul, h1, one_mul]

lemma abs_χr_le (a : ZMod p) : |χr a| ≤ 1 := by
  unfold χr
  rcases eq_or_ne a 0 with ha | ha
  · simp [ha]
  · rcases quadraticChar_dichotomy ha with h | h <;> simp [h]

/-- ∑_{x∈S} f(x)². -/
def n2 (S : Finset (ZMod p)) (f : ZMod p → ℝ) : ℝ := ∑ x ∈ S, f x ^ 2

/-- fᵀ A_S f. -/
noncomputable def Qf (S : Finset (ZMod p)) (f : ZMod p → ℝ) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ S, f x * f y * χr (x - y)

/-- hᵀ A_{T,U} f. -/
noncomputable def cross (T U : Finset (ZMod p)) (h f : ZMod p → ℝ) : ℝ :=
  ∑ x ∈ T, ∑ z ∈ U, h x * χr (x - z) * f z

lemma n2_nonneg (S : Finset (ZMod p)) (f : ZMod p → ℝ) : 0 ≤ n2 S f :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- Gershgorin-type bound |fᵀ A_T f| ≤ |T| ‖f‖². -/
lemma abs_Qf_le_card (T : Finset (ZMod p)) (f : ZMod p → ℝ) : |Qf T f| ≤ T.card * n2 T f := by
  unfold Qf n2
  calc |∑ x ∈ T, ∑ y ∈ T, f x * f y * χr (x - y)|
      ≤ ∑ x ∈ T, ∑ y ∈ T, |f x| * |f y| := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
        rw [abs_mul, abs_mul]
        have h1 := abs_χr_le (x - y)
        have h2 : 0 ≤ |f x| * |f y| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
        nlinarith
    _ = (∑ x ∈ T, |f x|) ^ 2 := by rw [sq, sum_mul_sum]
    _ ≤ T.card * ∑ x ∈ T, |f x| ^ 2 := sq_sum_le_card_mul_sum_sq
    _ = T.card * ∑ x ∈ T, f x ^ 2 := by simp [sq_abs]

/-- **Lemma 4.2 (Schur test)**: if the correlations ∑_{z∈P} χ(x-z)χ(x'-z), x ≠ x' ∈ T,
are bounded by W, then (hᵀ A_{T,P} f)² ≤ (|P| + (|T|-1) W) ‖h‖² ‖f‖². -/
lemma cross_sq_le (T P : Finset (ZMod p)) (W : ℝ) (hW0 : 0 ≤ W)
    (hW : ∀ x ∈ T, ∀ x' ∈ T, x ≠ x' → |∑ z ∈ P, χr (x - z) * χr (x' - z)| ≤ W)
    (h f : ZMod p → ℝ) :
    (cross T P h f) ^ 2 ≤ (P.card + (T.card - 1) * W) * n2 T h * n2 P f := by
  set u : ZMod p → ℝ := fun z => ∑ x ∈ T, h x * χr (x - z) with hu
  have hc : cross T P h f = ∑ z ∈ P, u z * f z := by
    unfold cross; rw [Finset.sum_comm (s := T) (t := P)]; refine sum_congr rfl fun z _ => ?_
    rw [hu]; simp only [sum_mul]
  have hCS := sum_mul_sq_le_sq_mul_sq P u f
  -- ∑_z u z ² as a double sum over T
  have hU : ∑ z ∈ P, u z ^ 2 =
      ∑ x ∈ T, ∑ x' ∈ T, h x * h x' * ∑ z ∈ P, χr (x - z) * χr (x' - z) := by
    calc ∑ z ∈ P, u z ^ 2
        = ∑ z ∈ P, ∑ x ∈ T, ∑ x' ∈ T, h x * h x' * (χr (x - z) * χr (x' - z)) := by
          refine sum_congr rfl fun z _ => ?_
          simp only [hu]
          rw [sq, sum_mul_sum]
          exact sum_congr rfl fun x _ => sum_congr rfl fun x' _ => by ring
      _ = ∑ x ∈ T, ∑ z ∈ P, ∑ x' ∈ T, h x * h x' * (χr (x - z) * χr (x' - z)) := Finset.sum_comm
      _ = ∑ x ∈ T, ∑ x' ∈ T, ∑ z ∈ P, h x * h x' * (χr (x - z) * χr (x' - z)) :=
          sum_congr rfl fun x _ => Finset.sum_comm
      _ = _ := by simp only [mul_sum]
  have hdiag : ∀ x, |∑ z ∈ P, χr (x - z) * χr (x - z)| ≤ P.card := by
    intro x
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ z ∈ P, |χr (x - z) * χr (x - z)| ≤ ∑ z ∈ P, (1 : ℝ) := by
          refine sum_le_sum fun z _ => ?_
          rw [abs_mul]; have := abs_χr_le (x - z)
          nlinarith [abs_nonneg (χr (x - z))]
      _ = P.card := by simp
  have hbound : ∑ x ∈ T, ∑ x' ∈ T, h x * h x' * ∑ z ∈ P, χr (x - z) * χr (x' - z) ≤
      (P.card + (T.card - 1) * W) * n2 T h := by
    have step1 : ∑ x ∈ T, ∑ x' ∈ T, h x * h x' * ∑ z ∈ P, χr (x - z) * χr (x' - z) ≤
        ∑ x ∈ T, ∑ x' ∈ T, (|h x| * |h x'| * W + (if x = x' then |h x| * |h x'| * (P.card - W) else 0)) := by
      refine sum_le_sum fun x hx => sum_le_sum fun x' hx' => ?_
      have hab : 0 ≤ |h x| * |h x'| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
      have e : h x * h x' * ∑ z ∈ P, χr (x - z) * χr (x' - z) ≤
          |h x| * |h x'| * |∑ z ∈ P, χr (x - z) * χr (x' - z)| := by
        rw [← abs_mul, ← abs_mul]; exact le_abs_self _
      split_ifs with hxx
      · subst hxx
        have := hdiag x
        nlinarith
      · have := hW x hx x' hx' hxx
        nlinarith
    have step2 : ∑ x ∈ T, ∑ x' ∈ T, (|h x| * |h x'| * W + (if x = x' then |h x| * |h x'| * (P.card - W) else 0))
        = W * (∑ x ∈ T, |h x|) ^ 2 + (P.card - W) * n2 T h := by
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
    _ ≤ ((P.card + (T.card - 1) * W) * n2 T h) * n2 P f := by
        rw [hU]; exact mul_le_mul_of_nonneg_right hbound (n2_nonneg P f)
    _ = _ := by ring


/-- **Lemma 4.3 (pieces)**: if S₀ is covered by blocks P j (assignment σ) and each
T × P j cross form satisfies (hᵀA f)² ≤ B j ‖h‖²‖f‖², then
|hᵀ A_{T,S₀} f| ≤ √(∑ B) ‖h‖ ‖f‖. -/
lemma abs_cross_pieces {r : ℕ} (T S0 : Finset (ZMod p)) (P : Fin r → Finset (ZMod p))
    (σ : ZMod p → Fin r) (hσ : ∀ z ∈ S0, z ∈ P (σ z)) (B : Fin r → ℝ) (hB0 : ∀ j, 0 ≤ B j)
    (hB : ∀ j (h f : ZMod p → ℝ), (cross T (P j) h f) ^ 2 ≤ B j * n2 T h * n2 (P j) f)
    (h f : ZMod p → ℝ) :
    |cross T S0 h f| ≤ Real.sqrt (∑ j, B j) * Real.sqrt (n2 T h) * Real.sqrt (n2 S0 f) := by
  classical
  let fj : Fin r → ZMod p → ℝ := fun j z => if z ∈ S0 ∧ σ z = j then f z else 0
  have hfilt : ∀ j, (P j).filter (fun z => z ∈ S0 ∧ σ z = j) = S0.filter (fun z => σ z = j) := by
    intro j; ext z; simp only [mem_filter]
    constructor
    · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2 ▸ hσ z h1, h1, h2⟩
  have hsumj : ∀ j (F : ZMod p → ℝ), ∑ z ∈ P j, F z * fj j z = ∑ z ∈ S0.filter (fun z => σ z = j), F z * f z := by
    intro j F
    rw [← hfilt j, sum_filter]
    refine sum_congr rfl fun z _ => ?_
    simp only [fj]; split_ifs <;> simp
  have hcross : cross T S0 h f = ∑ j, cross T (P j) h (fj j) := by
    unfold cross
    rw [Finset.sum_comm (s := (univ : Finset (Fin r))) (t := T)]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_congr rfl (fun j _ => hsumj j (fun z => h x * χr (x - z)))]
    exact (sum_fiberwise S0 σ (fun z => h x * χr (x - z) * f z)).symm
  have hn2 : ∑ j, n2 (P j) (fj j) = n2 S0 f := by
    unfold n2
    have : ∀ j, ∑ z ∈ P j, fj j z ^ 2 = ∑ z ∈ S0.filter (fun z => σ z = j), f z ^ 2 := by
      intro j
      rw [← hfilt j, sum_filter]
      refine sum_congr rfl fun z _ => ?_
      simp only [fj]; split_ifs <;> simp
    simp only [this]
    exact sum_fiberwise S0 σ (fun z => f z ^ 2)
  have hj : ∀ j, |cross T (P j) h (fj j)| ≤ Real.sqrt (B j) * Real.sqrt (n2 T h) * Real.sqrt (n2 (P j) (fj j)) := by
    intro j
    rw [← Real.sqrt_mul (hB0 j), ← Real.sqrt_mul (mul_nonneg (hB0 j) (n2_nonneg _ _))]
    exact Real.abs_le_sqrt (hB j h (fj j))
  rw [hcross]
  calc |∑ j, cross T (P j) h (fj j)| ≤ ∑ j, |cross T (P j) h (fj j)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, Real.sqrt (n2 T h) * (Real.sqrt (B j) * Real.sqrt (n2 (P j) (fj j))) :=
        sum_le_sum fun j _ => (hj j).trans (le_of_eq (by ring))
    _ = Real.sqrt (n2 T h) * ∑ j, Real.sqrt (B j) * Real.sqrt (n2 (P j) (fj j)) := by rw [mul_sum]
    _ ≤ Real.sqrt (n2 T h) * (Real.sqrt (∑ j, Real.sqrt (B j) ^ 2) *
          Real.sqrt (∑ j, Real.sqrt (n2 (P j) (fj j)) ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (Real.sqrt_nonneg _)
    _ = Real.sqrt (∑ j, B j) * Real.sqrt (n2 T h) * Real.sqrt (n2 S0 f) := by
        simp only [Real.sq_sqrt (hB0 _), Real.sq_sqrt (n2_nonneg _ _), hn2]; ring

/-- fᵀ A_{S₀ ⊔ T} f = fᵀA_{S₀}f + fᵀA_T f + 2 fᵀA_{T,S₀} f. -/
lemma Qf_union (h4 : p % 4 = 1) (S0 T : Finset (ZMod p)) (hd : Disjoint S0 T) (f : ZMod p → ℝ) :
    Qf (S0 ∪ T) f = Qf S0 f + Qf T f + 2 * cross T S0 f f := by
  unfold Qf cross
  rw [sum_union hd]
  simp only [sum_union hd, sum_add_distrib]
  have hsw : ∑ x ∈ S0, ∑ y ∈ T, f x * f y * χr (x - y) = ∑ x ∈ T, ∑ z ∈ S0, f x * χr (x - z) * f z := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    rw [χr_symm h4]; ring
  have hsw2 : ∑ x ∈ T, ∑ y ∈ S0, f x * f y * χr (x - y) = ∑ x ∈ T, ∑ z ∈ S0, f x * χr (x - z) * f z :=
    sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [hsw, hsw2]; ring

lemma n2_union (S0 T : Finset (ZMod p)) (hd : Disjoint S0 T) (f : ZMod p → ℝ) :
    n2 (S0 ∪ T) f = n2 S0 f + n2 T f := by unfold n2; rw [sum_union hd]

/-- Assembly (proof of Theorem 4, finite part): with θ₀ for S₀ and the cross bound β,
|fᵀ A_{S₀⊔T} f| ≤ (max θ₀ |T| + β) ‖f‖². -/
lemma abs_Qf_union_le (h4 : p % 4 = 1) (S0 T : Finset (ZMod p)) (hd : Disjoint S0 T)
    (θ0 β : ℝ) (hθ0 : 0 ≤ θ0) (hβ : 0 ≤ β)
    (H0 : ∀ f, |Qf S0 f| ≤ θ0 * n2 S0 f)
    (HX : ∀ h f, |cross T S0 h f| ≤ β * Real.sqrt (n2 T h) * Real.sqrt (n2 S0 f))
    (f : ZMod p → ℝ) :
    |Qf (S0 ∪ T) f| ≤ (max θ0 T.card + β) * n2 (S0 ∪ T) f := by
  rw [Qf_union h4 S0 T hd, n2_union S0 T hd]
  set a := n2 S0 f; set b := n2 T f
  have ha : 0 ≤ a := n2_nonneg _ _
  have hb : 0 ≤ b := n2_nonneg _ _
  have h1 := H0 f
  have h2 := abs_Qf_le_card T f
  have h3 := HX f f
  have hamgm : 2 * (Real.sqrt b * Real.sqrt a) ≤ a + b := by
    have := sq_nonneg (Real.sqrt a - Real.sqrt b)
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
  have hM1 : θ0 ≤ max θ0 T.card := le_max_left _ _
  have hM2 : (T.card : ℝ) ≤ max θ0 T.card := le_max_right _ _
  calc |Qf S0 f + Qf T f + 2 * cross T S0 f f|
      ≤ |Qf S0 f| + |Qf T f| + 2 * |cross T S0 f f| := by
        have := abs_add_three (Qf S0 f) (Qf T f) (2 * cross T S0 f f)
        rw [abs_mul, abs_two] at this; exact this
    _ ≤ θ0 * a + T.card * b + 2 * (β * Real.sqrt b * Real.sqrt a) := by gcongr
    _ ≤ max θ0 T.card * a + max θ0 T.card * b + β * (a + b) := by
        have e : 2 * (β * Real.sqrt b * Real.sqrt a) = β * (2 * (Real.sqrt b * Real.sqrt a)) := by ring
        rw [e]
        have := mul_le_mul_of_nonneg_left hamgm hβ
        nlinarith [mul_le_mul_of_nonneg_right hM1 ha, mul_le_mul_of_nonneg_right hM2 hb]
    _ = (max θ0 T.card + β) * (a + b) := by ring

end PaleyFrame
