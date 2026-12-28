module

public import LogRank.LiftMomentWord
public import LogRank.SquareSlotFixed
public import LogRank.SquareSlotMass

/-! Completing the long concatenations gives columns in the actual positive moment space. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest.LiftMoment

open Finset Jet Matrix Square Compression
open scoped Classical

variable {I Z : Type} [DecidableEq I] [Fintype I] {D : ℕ} {η : ℝ}

private def completion (x : Finset I → Z → ℝ) (q : ℝ) : Op Z D :=
  Matrix.of fun a b => if a = Jet.empty Z D then 0 else alt x (a.val ++ b.val) / q

private theorem completion_col {x : Finset I → Z → ℝ} (hx : x ∅ = 0) (q : ℝ)
    (b : Key Z D) : (completion x q).col b ∈ positive x ∅ := by
  have he : (completion x q).col b =
      ∑ y : Finset I, ((-1 : ℝ) ^ y.card * Jet.eval (x yᶜ) b / q) •
        Jet.erase (Jet.eval (d := D) (x yᶜ - x ∅)) := by
    funext a
    rw [Finset.sum_apply]
    by_cases ha : a = Jet.empty Z D
    · simp [completion, ha, Jet.erase_empty]
    simp only [completion, col_apply, of_apply, ite_eq_right ha, alt, List.map_append,
      List.prod_append, Finset.sum_div, Pi.smul_apply, smul_eq_mul, hx, sub_zero,
      Jet.erase_eval, Pi.sub_apply, Jet.one, sub_zero, Jet.eval]
    refine sum_congr rfl fun y _ => ?_
    ring
  rw [he]
  exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (positive_eval x ∅ yᶜ)

variable [Fintype Z]

private theorem completion_fixed {x : Finset I → Z → ℝ} (hx : x ∅ = 0) (q : ℝ) :
    Jet.F x ∅ * completion (D := D) x q = completion x q := by
  ext a b
  have h := (mem_positive x ∅).mp (completion_col hx q b)
  exact congrFun (F_fix x ∅ h.1 h.2) a

theorem key_size (Z : Type) [Fintype Z] (D : ℕ) :
    (0 : ℝ) < Fintype.card (Key Z D) := by
  exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty (Key Z D) from ⟨Jet.empty Z D⟩)

private theorem completion_error (x : Finset I → Z → ℝ) (q : ℝ)
    (hη : 0 ≤ η) (hlong : ∀ l : List Z, D < l.length →
      |alt x l / q| ≤ η / (Fintype.card (Key Z D) : ℝ)) (a b : Key Z D) :
    |(hankel (sample (D := D) x q) - completion (D := D) x q) a b| ≤ η / (Fintype.card (Key Z D) : ℝ) := by
  rw [Matrix.sub_apply, Square.hankel, of_apply, completion, of_apply]
  by_cases ha : a = Jet.empty Z D
  · rw [ite_eq_left ha, ite_eq_left ha, sub_self, abs_zero]
    positivity
  rw [ite_eq_right ha, ite_eq_right ha]
  rcases le_or_gt (a.val.length + b.val.length) D with hl | hl
  · have he : ((merge Z D)ᵀ *ᵥ sample x q) (a,b) = alt x (a.val ++ b.val) / q :=
      merge_read a b hl (sample x q)
    rw [he, sub_self, abs_zero]
    positivity
  rw [merge_zero_long a b hl, zero_sub, abs_neg]
  exact hlong _ (by rwa [List.length_append])

theorem sample_cost {x : Finset I → Z → ℝ} (hx : x ∅ = 0) (q : ℝ)
    (hη : 0 ≤ η) (hlong : ∀ l : List Z, D < l.length →
      |alt x l / q| ≤ η / (Fintype.card (Key Z D) : ℝ)) :
    Cost (hankel (sample (D := D) x q) - Jet.F x ∅ * hankel (sample x q)) (η ^ 2) := by
  have hm : Angle.mass (hankel (sample (D := D) x q) - completion x q) ≤ η ^ 2 := by
    rw [Angle.mass_sum]
    calc
      _ ≤ ∑ _a : Key Z D, ∑ _b : Key Z D,
          (η / (Fintype.card (Key Z D) : ℝ)) ^ 2 := by
        refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (completion_error x q hη hlong a b) 2
      _ = _ := by
        have hw := key_size Z D
        simp only [sum_const, card_univ, nsmul_eq_mul]
        field_simp
  have he : hankel (sample (D := D) x q) - Jet.F x ∅ * hankel (sample x q) =
      (1 - Jet.F x ∅) * (hankel (sample x q) - completion x q) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, completion_fixed hx q]
    abel
  rw [he]
  have hc := (cost_one (F_orth (d := D) x ∅)).comp ((mass_cost _).weaken hm) zero_le_one
  rwa [one_mul] at hc

end LogRank.NilTest.LiftMoment
