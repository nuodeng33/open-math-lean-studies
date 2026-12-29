module

public import LogRank.PeriodCriterion

/-! Count distinct characters in a tight list with repetitions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Motion

open Finset Matrix Compression Moment Periods
open scoped Classical
variable {X Y Z Q : Type} {n k p q t h L d b c u m e r : ℕ}

variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] {χ : I → G → ℝ}
  {K H : AddSubgroup G} {B S U : Finset G}
variable {J : Type} [Fintype J] {F : G → Matrix J J ℝ} {v : G → J → ℝ}

theorem orthogonal (hχ : Signs χ) {a : G → ℝ} (ha : a ∈ Set.range χ) (i : I) :
    coef χ i a = if χ i = a then (Fintype.card G:ℝ) else 0 := by
  obtain ⟨j,rfl⟩ := ha
  by_cases he : χ i = χ j
  · simp [coef,he,hχ.sq]
  rw [ite_eq_right he]
  obtain ⟨z,hz⟩ := Function.ne_iff.mp he
  have hs : χ i z * χ j z = -1 := by
    rcases hχ.cases i z with hi|hi <;> rcases hχ.cases j z with hj|hj <;> norm_num [hi,hj] <;> exact (hz (hi.trans hj.symm)).elim
  have ht : coef χ i (χ j) = ∑ x, -(χ i x * χ j x) := by
    unfold coef
    rw [← Equiv.sum_comp (Equiv.addLeft z) (fun x => χ i x * χ j x)]
    exact sum_congr rfl fun x _ => by
      simp only [Equiv.coe_addLeft,hχ.add]
      rw [mul_mul_mul_comm,hs,neg_one_mul]
  rw [sum_neg_distrib] at ht
  unfold coef at *
  linarith

def indices (χ : I → G → ℝ) (a : G → ℝ) := univ.filter fun i => χ i = a

theorem repeats (hχ : Signs χ) {a : G → ℝ} (ha : a ∈ Set.range χ) :
    (indices χ a).card * Fintype.card G = Fintype.card I := by
  have ht := energy_formula hχ a
  have he : ∑ x, (a x)^2 = (Fintype.card G:ℝ) := by
    obtain ⟨j,rfl⟩ := ha
    simp [sq,hχ.sq]
  rw [he] at ht
  simp only [orthogonal hχ ha,ite_pow,zero_pow (by decide : 2 ≠ 0),← sum_filter,
    sum_const,nsmul_eq_mul] at ht
  have hu : ((indices χ a).card:ℝ) * Fintype.card G = (Fintype.card I:ℝ) := by
    apply mul_right_cancel₀ (by positivity : (Fintype.card G:ℝ) ≠ 0)
    rw [mul_assoc,← sq]
    exact ht
  exact_mod_cast hu

end LogRank.Motion
