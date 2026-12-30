import PoolLattice

open Matrix Module MeasureTheory Set Finset
namespace TestCost
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open TiltChoice

def norm8 (x : Eight → ℤ) : ℤ := x ⬝ᵥ rootG *ᵥ x

theorem even_norm (x : Eight → ℤ) : norm8 x = 2 * (x ⬝ᵥ rootK *ᵥ x) := by
  unfold norm8
  rw [is_even,Matrix.add_mulVec,dotProduct_add,
    Matrix.mulVec_transpose,dotProduct_comm x (x ᵥ* rootK),← Matrix.dotProduct_mulVec,two_mul]

theorem formula8 (x : Eight → ℤ) :
    (rootZᵀ *ᵥ x) ⬝ᵥ (rootZᵀ *ᵥ x) = 8 * norm8 x := by
  rw [Matrix.mulVec_transpose,← dotProduct_mulVec,←mulVec_transpose,mulVec_mulVec,
    eight_choices,Matrix.smul_mulVec,dotProduct_smul]
  rfl

theorem lower8 {z : Eight → ℤ} (hn : z ≠ 0) :
    2 ≤ norm8 (rootU *ᵥ z) := by
  let x := rootU *ᵥ z
  have hx : rootG *ᵥ x = z := by
    rw [show x = _ from rfl,mulVec_mulVec,unimodular,one_mulVec]
  have hh : rootZᵀ *ᵥ x ≠ 0 := by
    intro he
    have h := congrArg (rootZ *ᵥ ·) he
    rw [mulVec_zero,mulVec_mulVec,eight_choices,smul_mulVec,hx] at h
    exact smul_ne_zero (by decide : (8:ℤ) ≠ 0) hn h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hh
  have ht : 0 < (rootZᵀ *ᵥ x) ⬝ᵥ (rootZᵀ *ᵥ x) :=
    Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i,mem_univ _,mul_self_pos.mpr hi⟩
  rw [formula8] at ht
  change 2 ≤ norm8 x
  have he := even_norm x
  omega

theorem obstruction {z : Eight → ℤ} (hn : z ≠ 0) :
    ∃ x, 0 < cost (toR rootG) x ∧ 2 * cost (toR rootG) x ≤ (castVec z ⬝ᵥ x)^2 := by
  let y := rootU *ᵥ z
  have hv : rootG *ᵥ y = z := by
    unfold y
    rw [mulVec_mulVec,unimodular,one_mulVec]
  have hs : 2 ≤ norm8 y := lower8 hn
  have hn' : (2:ℝ) ≤ (norm8 y : ℝ) := by exact_mod_cast hs
  have hd : (norm8 y : ℝ) = castVec y ⬝ᵥ castVec z := by
    rw [norm8,hv]
    simp [castVec,dotProduct]
  refine ⟨castVec y,?_⟩
  rw [cost,←move_vec,hv,←hd,dotProduct_comm,←hd]
  exact ⟨by linarith,by nlinarith⟩

end
end TestCost
