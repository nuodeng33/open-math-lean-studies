module

public import LogRank.SkylarkRename
public import LogRank.IvoryBase

/-! Combine positive symmetric word targets without changing the projection tolerance. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Skylark

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev Fold
variable {Z V I : Type} [Fintype Z] [Fintype V] [Fintype I] {d s k m j n N : ℕ}
    {P H A B C : Op Z d} {f u v x a : Coef Z d} {L η ξ b r : ℝ}


theorem hankel_linear (x y : Coef Z d) (r t : ℝ) :
    hankel (r • x + t • y) = r • hankel x + t • hankel y := by
  ext i j
  by_cases h : i = empty Z d <;>
    simp [hankel,h,mulVec_add,mulVec_smul]

theorem kernel_linear (x y : Coef Z d) (r t : ℝ) :
    kernel (r • x + t • y) = r • kernel x + t • kernel y := by
  simp only [kernel,hankel_linear,Matrix.mul_add,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul]

def blend (v u : Coef Z d) (b : ℝ) := (1/2:ℝ) • v + (1/(2*b)) • u

theorem blend_cost (hb : 0 < b) {r : ℝ} (_hr : 0 ≤ r)
    (hx : en v ≤ r) (hy : en u ≤ b^2*r) : en (blend v u b) ≤ r := by
  apply (en_add _ _).trans
  rw [en_factor,en_factor]
  apply (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hx (sq_nonneg _)) (mul_le_mul_of_nonneg_left hy (sq_nonneg _)))
      zero_le_two).trans_eq
  field_simp
  ring

theorem blend_target (hb : 0 < b) (hv : Jade.Target P η v) (hu : central u)
    (he : en u ≤ b^2) (hc : Cost (hankel u - P*hankel u) (b^2*η^2)) :
    Jade.Target P η (blend v u b) := by
  refine ⟨blend_cost hb zero_le_one hv.small (by rwa [mul_one]),?_,?_⟩
  · intro i j h
    simp only [blend,Pi.add_apply,Pi.smul_apply,hv.symm i j h,hu i j h]
  intro x
  rw [blend,hankel_linear,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,add_sub_add_comm,
    ← smul_sub,← smul_sub,add_mulVec,smul_mulVec,smul_mulVec]
  exact blend_cost hb (mul_nonneg (sq_nonneg _) (en_nn _)) (hv.close x)
    ((hc x).trans_eq (mul_assoc _ _ _))

end LogRank.Skylark
