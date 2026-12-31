import MovingAvoid
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section

namespace MovingSource

open Module Filter Topology

open scoped Matrix Matrix.Norms.Elementwise

variable {I N : Type*} [Fintype I] [Fintype N]

def pairing : Blocks I N →ₗ[ℂ] Dual ℂ (Blocks I N) :=
  LinearMap.mk₂ ℂ (fun (x y : Blocks I N) => ∑ i, ∑ a, ∑ b, x i a b * y i a b)
    (by intro x y z; simp [add_mul,Finset.sum_add_distrib])
    (by intro c x y; simp [mul_assoc,Finset.mul_sum])
    (by intro x y z; simp [mul_add,Finset.sum_add_distrib])
    (by intro c x y; simp only [Pi.smul_apply,Matrix.smul_apply, smul_eq_mul,Finset.mul_sum,
                                  mul_left_comm c])

theorem pair_val (x y : Blocks I N) :
    pairing x y = ∑ i, ∑ a, ∑ b, x i a b * y i a b := rfl

theorem faithful : Function.Injective (pairing (I:=I) (N:=N)) := by
  classical
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  funext j
  ext a b
  let y : Blocks I N := fun i => Matrix.of fun u v =>
    if j=i then if a=u then if b=v then (1:ℂ) else 0 else 0 else 0
  have ht := LinearMap.congr_fun hx y
  simpa [pair_val,y,mul_ite] using ht

theorem perfect : Function.Surjective (pairing (I:=I) (N:=N)) := by
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K:=ℂ) (V:=Blocks I N)).symm).mp faithful

def tr (g : Blocks I N) : Blocks I N := fun i => (g i)ᵀ

theorem pair_tr (x y : Blocks I N) :
    pairing x (tr y) = pairing (tr x) y := by
  simp only [pair_val,tr,Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]

theorem pair_move (g x y : Blocks I N) :
    pairing x (turn (tr g) y) = pairing (turn g x) y := by
  simp only [pair_val,tr,turn_val,Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs =>
    arg 2
    ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  ring

theorem pair_test (g x y : Blocks I N) :
    pairing x (turn (tr g) (symm y)) = pairing (test g x) y := by
  have add (z : Blocks I N) : symm z=z+tr z := rfl
  rw [pair_move]
  change _ = pairing (symm (turn g x)) _
  rw [add,add,map_add,pair_tr,map_add,LinearMap.add_apply]

end MovingSource
