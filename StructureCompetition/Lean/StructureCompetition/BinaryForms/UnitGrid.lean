module

public import StructureCompetition.BinaryForms.ProjectionLower
public import Mathlib.Algebra.Group.ForwardDiff

/-! The leading coefficient forces a large value on a unit grid, including degree zero. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

theorem unit_grid_bound (f : ℝ → ℝ) {m : ℕ} {x M : ℝ}
    (hh : ∀ j : ℕ, j≤m → |f (x+j)|≤M) :
    |(fwdDiff 1)^[m] f x|≤2^m*M := by
  induction m generalizing x with
  | zero => simpa using hh 0 le_rfl
  | succ m ih =>
    have hx := ih (fun j hj => hh j (by omega))
    have ha : ∀ j : ℕ, j≤m → |f (x+1+j)|≤M := by
      intro j hj
      have ht := hh (j+1) (by omega)
      rw [Nat.cast_add,Nat.cast_one,add_comm (j:ℝ),←add_assoc] at ht
      exact ht
    rw [Function.iterate_succ_apply',fwdDiff,pow_succ]
    exact (abs_sub _ _).trans (by linarith only [hx,ih ha])

theorem factorial_lower (m : ℕ) : ((m:ℝ)/3)^m≤m.factorial := by
  have hh := Real.pow_div_factorial_le_exp m (Nat.cast_nonneg _) m
  rw [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos m),
    show (m:ℝ)=(m:ℝ)*1 by ring,Real.exp_natCast_mul,mul_one] at hh
  rw [div_pow,div_le_iff₀ (by positivity),mul_comm]
  exact hh.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by linarith only [Real.exp_one_lt_d9]) m)
    (Nat.cast_nonneg _))

theorem unit_grid_monic {P : ℝ[X]} (hp : P.Monic) {m : ℕ} (hm : P.natDegree=m) :
    ∃ j : ℕ, j≤m ∧ ((m:ℝ)/6)^m≤|P.eval (j:ℝ)| := by
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image (Finset.range (m+1))
    (fun k => |P.eval (k:ℝ)|) (Finset.nonempty_range_iff.mpr (by omega))
  refine ⟨j,by simpa using hj,?_⟩
  have hh := unit_grid_bound (fun z => P.eval z) (x := 0) (m := m)
    (M := |P.eval (j:ℝ)|) (by
      intro k hk
      simpa using hmax k (Finset.mem_range.mpr (by omega)))
  have he := congrFun (Polynomial.fwdDiff_iter_degree_eq_factorial P) 0
  rw [hm,hp.leadingCoeff,one_smul] at he
  rw [he,Pi.natCast_apply,abs_of_nonneg (Nat.cast_nonneg _)] at hh
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<2^m)
  rw [←mul_pow,show 2*((m:ℝ)/6)=m/3 by ring]
  exact (factorial_lower _).trans hh

end
end StructureCompetition.BinaryForms
