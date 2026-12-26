module

public import Connections.DegreeTwenty
public import Connections.SecondTerm

/-! Interface between the actual program spaces and SECOND-TERM.md (1).
The two geometric estimates below are obligations. No asymptotic estimate
is taken as an ambient assumption. -/

@[expose] public section

namespace MultiplicationBudget.AlgebraicBoundary
open Polynomial

theorem outputs_mono {m n r : ℕ} (h : m ≤ n) : exactOutputs m r ⊆ exactOutputs n r := by
  rintro v ⟨hl, p, k, hk, prog, deg, entries⟩
  exact ⟨hl, p, k, hk.trans h, prog, deg, entries⟩

theorem d_mono : Monotone d := by
  intro m n h
  apply (d_greatest n).2
  intro v hv
  exact closure_mono (outputs_mono h) ((d_greatest m).1 v hv)

theorem D_mono : Monotone D := by
  intro m n h
  apply (D_greatest n).2
  intro q vanish
  exact (D_greatest m).1 q fun v hv => vanish v (outputs_mono h hv)

theorem of_exact {m r : ℕ} (covers : ∀ p : ℝ[X], p ≠ 0 → p.natDegree = r →
    ∃ n ≤ m, Computes (inputs ℝ) n p) : DenseAt m r := by
  intro v hv
  obtain ⟨p,np,dp,e⟩ := OneHole.realize v hv
  obtain ⟨n,hn,run⟩ := covers p np dp
  exact subset_closure ⟨hv, p, n, hn, run, dp, e⟩

end MultiplicationBudget.AlgebraicBoundary

namespace MultiplicationBudget.SecondTerm
open Polynomial AlgebraicBoundary Filter Asymptotics
noncomputable section

/-- Some exact-degree stratum above the stated lower threshold is dense.
No downward closure hypothesis is required. -/
def Forward : Prop := ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
  ∃ r : ℕ, DenseAt m r ∧ (m : ℝ)^2 - leading m - C * scale m ≤ r

/-- No exact-degree stratum above the upper threshold is dense. -/
def ReverseBound : Prop := ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
  ∀ r : ℕ, (m : ℝ)^2 - leading m + C * scale m < r → ¬ DenseAt m r

/-- The all-target construction requested in GENERAL-TAPERED.md. -/
def ExactThrough : Prop := ∃ C : ℝ, ∀ᶠ m : ℕ in atTop,
  ∀ p : ℝ[X], (p.natDegree : ℝ) ≤ (m : ℝ)^2 - leading m - C * scale m →
    ∃ n ≤ m, Computes (inputs ℝ) n p

/-- A sufficient rational obstruction formulated in the raw real model. -/
def RationalObstructions : Prop := ∃ C : ℝ, ∀ᶠ m : ℕ in atTop,
  ∀ r : ℕ, (m : ℝ)^2 - leading m + C * scale m < r →
    ∃ q : MvPolynomial (Fin (r+1)) ℚ, q ≠ 0 ∧
      ∀ v ∈ exactOutputs m r, MvPolynomial.aeval v q = 0

private theorem scale_nonneg (m : ℕ) : 0 ≤ scale m := by unfold scale; positivity

theorem scale_eventually_one : ∀ᶠ m : ℕ in atTop, 1 ≤ scale m := by
  have b := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((Real.isLittleO_logb_id_atTop (b := 2)).bound (by norm_num : (0:ℝ) < 1))
  filter_upwards [b, T_atTop.eventually (eventually_gt_atTop 0)] with m hb ht
  have le : T m ≤ (m : ℝ) := by
    simpa only [Real.norm_eq_abs, id_eq, one_mul, abs_of_nonneg (Nat.cast_nonneg m : 0 ≤ (m : ℝ)),
      abs_of_pos ht] using (show ‖T m‖ ≤ 1 * ‖(m : ℝ)‖ from hb)
  apply (one_le_div (by positivity : 0 < (T m)^2)).mpr
  exact pow_le_pow_left₀ ht.le le 2

/-- The real-valued threshold may fall strictly between two integers.
The loss of one degree is absorbed at the actual error scale. -/
theorem forward_of_exact_through (h : ExactThrough) : Forward := by
  obtain ⟨C,h⟩ := h
  refine ⟨|C|+1, by positivity, ?_⟩
  filter_upwards [h, scale_eventually_one] with m programs large
  let B := (m : ℝ)^2 - leading m - C * scale m
  have lower : (m : ℝ)^2 - leading m - (|C|+1)*scale m ≤ B-1 := by
    unfold B
    linarith [mul_le_mul_of_nonneg_right (le_abs_self C) (scale_nonneg m)]
  by_cases hp : 0 ≤ B
  · refine ⟨⌊B⌋₊, of_exact ?_, lower.trans ?_⟩
    · intro p _ degree
      apply programs
      rw [degree]
      exact Nat.floor_le hp
    · linarith [Nat.lt_floor_add_one B]
  · exact ⟨0, dense_zero m, lower.trans (by push_cast; linarith)⟩

theorem reverse_of_obstructions (h : RationalObstructions) : ReverseBound := by
  obtain ⟨C,h⟩ := h
  refine ⟨|C|+1, by positivity, ?_⟩
  filter_upwards [h] with m obstructions
  intro r high dense
  have le := mul_le_mul_of_nonneg_right (show C ≤ |C|+1 by linarith [le_abs_self C]) (scale_nonneg m)
  obtain ⟨q,hq,zero⟩ := obstructions r (by linarith)
  exact hq (of_dense dense q zero)

theorem fractional_iff_inputs : Fractional ↔ Forward ∧ ReverseBound := by
  constructor
  · intro h
    obtain ⟨C,hC,bound⟩ := isBigO_iff'.mp h
    constructor
    · refine ⟨C,hC,?_⟩
      filter_upwards [bound] with m b
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (scale_nonneg m)] at b
      refine ⟨d m, (d_greatest m).1, ?_⟩
      unfold deficit at b
      linarith [(abs_le.mp b).2]
    · refine ⟨C,hC,?_⟩
      filter_upwards [bound] with m b
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (scale_nonneg m)] at b
      intro r hr dense
      have le : (r:ℝ) ≤ d m := by exact_mod_cast (d_greatest m).2 dense
      unfold deficit at b
      linarith [(abs_le.mp b).1]
  · rintro ⟨⟨C,_,forward⟩,⟨B,_,reverseBound⟩⟩
    refine isBigO_iff.mpr ⟨max C B, ?_⟩
    filter_upwards [forward, reverseBound] with m l u
    obtain ⟨r,dense,lower⟩ := l
    have le : (r : ℝ) ≤ d m := by exact_mod_cast (d_greatest m).2 dense
    have upper : (d m : ℝ) ≤ (m : ℝ)^2 - leading m + B * scale m :=
      le_of_not_gt fun high => u _ high (d_greatest m).1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (scale_nonneg m), deficit]
    apply abs_le.mpr
    constructor
    · linarith [mul_le_mul_of_nonneg_right (le_max_right C B) (scale_nonneg m)]
    · linarith [mul_le_mul_of_nonneg_right (le_max_left C B) (scale_nonneg m)]

theorem two_term_iff_inputs : TwoTerm ↔ Forward ∧ ReverseBound :=
  fractional_iff_two_term.symm.trans fractional_iff_inputs

theorem of_construction_and_obstructions (f : ExactThrough) (b : RationalObstructions) :
    TwoTerm ∧ BoundedRemainder ∧ ∀ᶠ m : ℕ in atTop, 0 < deficit m := by
  have frac := fractional_iff_inputs.mpr ⟨forward_of_exact_through f, reverse_of_obstructions b⟩
  exact ⟨fractional_iff_two_term.mp frac, fractional_iff_bounded.mp frac,
    (positive_and_bounded frac).1⟩

end
end MultiplicationBudget.SecondTerm
