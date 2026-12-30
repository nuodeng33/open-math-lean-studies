import PoolMenu

open Matrix Module MeasureTheory Set Finset
namespace TestCost
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open scoped Matrix.Norms.Elementwise

def atoms (ι : Type*) : Set (Matrix ι ι ℝ) := {T | ∃ z : ι → ℤ, z ≠ 0 ∧ toR (outer z) = T}

def reflect (ι : Type*) : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ where
  toFun X := (2:ℝ)⁻¹ • (X + Xᵀ)
  map_add' X Y := by
    simp only [transpose_add,smul_add]
    abel
  map_smul' a X := by
    simp only [transpose_smul,RingHom.id_apply,← smul_add]
    exact smul_comm _ _ _

omit [Fintype ι] [DecidableEq ι] in
theorem halve (X : Matrix ι ι ℝ) : (2:ℝ)⁻¹ • (X+X) = X := by
  rw [← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

omit [Fintype ι] [DecidableEq ι] in
theorem onto_atoms {X : Matrix ι ι ℝ} (hx : X ∈ saturation ι) :
    reflect ι X ∈ atoms ι := by
  obtain ⟨m,hm,hx⟩ := hx
  refine ⟨m,hm,?_⟩
  change _ = (2:ℝ)⁻¹ • (X+Xᵀ)
  rw [hx,halve]

theorem full_hull [Nontrivial ι] {S : Matrix ι ι ℝ} (hp : S.PosSemidef) (hd : 1 ≤ S.det) :
    S ∈ convexHull ℝ (atoms ι) := by
  have ht : (saturation ι).Nonempty := ⟨_,included (one_ne_zero : (1:ι → ℤ) ≠ 0)⟩
  have ha : ∀ f : Matrix ι ι ℝ →L[ℝ] ℝ, f ≠ 0 → ∃ y ∈ saturation ι, f y < f S := by
    intro f hn
    exact all_prices hp hd (f := f.toLinearMap)
      (fun h => hn (ContinuousLinearMap.ext (fun x => DFunLike.congr_fun h x)))
  obtain ⟨U,hu,hx⟩ := finite_menu ht ha
  have h : S ∈ convexHull ℝ (saturation ι) := convexHull_mono hu hx
  have hi : reflect ι '' (saturation ι) ⊆ atoms ι := by
    rintro _ ⟨x,hx,rfl⟩
    exact onto_atoms hx
  apply convexHull_mono hi
  rw [← LinearMap.image_convexHull]
  refine ⟨S,h,?_⟩
  change (2:ℝ)⁻¹ • (S+Sᵀ) = S
  have hs := hp.1.eq
  rw [conjTranspose_eq_transpose_of_trivial] at hs
  rw [hs,halve]

end
end TestCost
