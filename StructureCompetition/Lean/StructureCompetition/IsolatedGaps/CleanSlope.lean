module

public import StructureCompetition.IsolatedGaps.Slopes

/-! Exact pivot elimination for the moving quartic and all higher pure powers. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

def slopeRows : Finset ℕ := {28,21,14,7,6,4,2,1,0}

def cleanLow (t : ℝ) (p : ℝ[X]) := clearEarly p - C (t*p.coeff 4)*X^3

def cleanSlope (t : ℝ) (p : ℝ[X]) :=
  cleanLow t (trim 6 (X^6) (trim 7 (X^7) (trim 14 (X^14) (trim 21 (X^21) (trim 28 (X^28) p)))))

variable (t : ℝ)

lemma slope_degree : (slopeQuartic t).natDegree = 4 := by
  have h : (C t * X^3).natDegree < (X^4 : ℝ[X]).natDegree := by
    apply (natDegree_C_mul_le ..).trans_lt
    simp
  rw [slopeQuartic,natDegree_add_eq_left_of_natDegree_lt h,natDegree_X_pow]

lemma low_rule : Rule (slopeLow t) baseRows (cleanLow t) where
  difference p := by
    let f := C (p.coeff 2)*X^2 + C (p.coeff 1)*X + C (p.coeff 0)
    have hf : f ∈ first := by
      have hc : C (p.coeff 0) ∈ first := constant_in (old_mem initial_one) _
      exact first.add_mem (first.add_mem (mul_C_mem _ (first_power (by decide)))
        (mul_C_mem _ (old_mem initial_X))) hc
    have hq : slopeQuartic t ∈ slopeLow t := new_mem _ _
    convert (slopeLow t).add_mem (old_mem hf) (mul_C_mem (p.coeff 4) hq) using 1
    dsimp only [cleanLow,clearEarly,f,slopeQuartic]
    rw [map_mul]
    ring
  cleared p := by
    apply (base_rule.cleared p).sub
    simp only [Off,baseRows,Finset.mem_insert,Finset.mem_singleton]
    rintro i (rfl|rfl|rfl|rfl) <;> simp only [coeff_C_mul,coeff_X_pow] <;> norm_num
  shape p hp hn := by
    have h₄ : 2^1 < (slopeQuartic t).natDegree := by rw [slope_degree];decide
    rcases high_augment (program_degree program_first) h₄ hp with h|h
    · exact base_rule.shape p (old_mem h) hn
    rw [h,slope_degree]
    decide

lemma slope_bound4 : bounded (slopeLow t) 4 := program_degree (slope_low_program t)

lemma slope_bound6 : bounded (slopeSix t) 6 :=
  bounded_augment (bounded_mono (slope_bound4 t) (by decide)) (by simp)

lemma slope_bound7 : bounded (slopeSeven t) 7 :=
  bounded_augment (bounded_mono (slope_bound6 t) (by decide)) (by simp)

lemma slope_bound14 : bounded (slopeFourteen t) 14 :=
  bounded_augment (bounded_mono (slope_bound7 t) (by decide)) (by simp)

lemma slope_bound21 : bounded (slopeTwentyOne t) 21 :=
  bounded_augment (bounded_mono (slope_bound14 t) (by decide)) (by simp)

lemma slope_bound28 : bounded (slopeOld t) 28 :=
  bounded_augment (bounded_mono (slope_bound21 t) (by decide)) (by simp)

theorem slope_rule : Rule (slopeOld t) slopeRows (cleanSlope t) := by
  have r4 := low_rule t
  have r6 := r4.extend (slope_bound4 t) (by decide : 4 < 6) (natDegree_X_pow 6) (by simp)
  have r7 := r6.extend (slope_bound6 t) (by decide : 6 < 7) (natDegree_X_pow 7) (by simp)
  have r14 := r7.extend (slope_bound7 t) (by decide : 7 < 14) (natDegree_X_pow 14) (by simp)
  have r21 := r14.extend (slope_bound14 t) (by decide : 14 < 21) (natDegree_X_pow 21) (by simp)
  exact r21.extend (slope_bound21 t) (by decide : 21 < 28) (natDegree_X_pow 28) (by simp)

end

end StructureCompetition.IsolatedGaps
