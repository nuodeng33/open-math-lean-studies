import MovingSelf

noncomputable section

namespace MovingSource

open Module Filter Topology

variable {I N : Type*} [DecidableEq I]

theorem outer_id (u v x y : ℂ) :
    2*(u*star y) =
      (u+v)*star (x+y)-u*star x-v*star y +
      Complex.I*((u+Complex.I*v)*star (x+Complex.I*y)-u*star x-v*star y) := by
  have hi : star Complex.I = -Complex.I := Complex.conj_I
  simp only [star_add,star_mul,hi]
  linear_combination (u*star y-v*star x+Complex.I*(v*star y)) * Complex.I_sq

theorem ray_mix (i : I) (u v : N → ℂ) :
    (2:ℂ) • ray i u v =
      ray i (u+v) (u+v)-ray i u u-ray i v v +
      Complex.I • (ray i (u+Complex.I • v) (u+Complex.I • v)-ray i u u-ray i v v) := by
  funext j
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,ray]
  split
  · ext a b
    simp only [Matrix.smul_apply,Matrix.vecMulVec_apply,Matrix.add_apply,Matrix.sub_apply,
      Pi.star_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    exact outer_id _ _ _ _
  · simp

theorem ray_cross (R : Submodule ℂ (Blocks I N))
    (hr : ∀ i (u : N → ℂ), ray i u u ∈ R)
    (i : I) (u v : N → ℂ) : ray i u v ∈ R := by
  have hm : (2:ℂ) • ray i u v ∈ R := by
    rw [ray_mix]
    exact R.add_mem (R.sub_mem (R.sub_mem (hr _ _) (hr _ _)) (hr _ _))
      (R.smul_mem _ (R.sub_mem (R.sub_mem (hr _ _) (hr _ _)) (hr _ _)))
  simpa only [inv_smul_smul₀ (show (2:ℂ)≠0 from by norm_num)] using R.smul_mem (2:ℂ)⁻¹ hm

variable [Fintype I] [Fintype N] [DecidableEq N]

def axes (a : N) : N → ℂ := fun b => if a=b then 1 else 0

def conjugateRow (g : Blocks I N) (i : I) (a : N) : N → ℂ :=
  fun b => star (g i a b)

theorem row_sum (g : Blocks I N) :
    (∑ i, ∑ a, ray i (axes a) (conjugateRow g i a)) = g := by
  funext j
  simp [Finset.sum_apply,ray]
  ext a b
  simp [Matrix.sum_apply,Matrix.vecMulVec_apply,axes,conjugateRow,ite_mul]

theorem ray_span (R : Submodule ℂ (Blocks I N))
    (hr : ∀ i (u : N → ℂ), ray i u u ∈ R) (g : Blocks I N) : g ∈ R := by
  rw [← row_sum g]
  exact R.sum_mem (fun _ _ => R.sum_mem (fun _ _ => ray_cross R hr _ _ _))

end MovingSource
