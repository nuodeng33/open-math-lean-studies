import TriangleBasis

noncomputable section

namespace TriangleReturn

open Finset
open scoped RealInnerProductSpace

variable {E I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype I] [Fintype J]

variable [FiniteDimensional ℝ E]

abbrev Perp (y : E) := ↥((ℝ ∙ y)ᗮ)

def restrictB (t : Tri E) (y : E) : Plane (Perp y) :=
  LinearMap.mk₂ ℝ (fun u v : Perp y => t y u.val v.val)
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

def sliceEnd (t : Tri E) (y : E) : Perp y →ₗ[ℝ] Perp y :=
  let e := (InnerProductSpace.toDual ℝ (Perp y)).symm
  { toFun := fun u => e (LinearMap.toContinuousLinearMap (restrictB t y u))
    map_add' := by intros;simp
    map_smul' := by intros;simp }

theorem sliceEntry (t : Tri E) (y : E) (u v : Perp y) :
    ⟪sliceEnd t y u,v⟫ = t y u.val v.val := by
  change ⟪(InnerProductSpace.toDual ℝ (Perp y)).symm
    (LinearMap.toContinuousLinearMap (restrictB t y u)),v⟫ = _
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

theorem symmetricEnd {t : Tri E} (ht : Symmetric t) (y : E) :
    (sliceEnd t y).IsSymmetric := by
  intro u v
  rw [real_inner_comm _ u, sliceEntry,sliceEntry]
  exact ht.back ..

theorem eigens (t : Tri E) (ht : Symmetric t) (y : E) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℝ (Perp y))) ℝ (Perp y))
      (c : Fin (Module.finrank ℝ (Perp y)) → ℝ), ∀ i j, t y (b i).val (b j).val = diag c i j := by
  let h := symmetricEnd ht y
  refine ⟨h.eigenvectorBasis rfl,h.eigenvalues rfl,?_⟩
  intro i j
  rw [←sliceEntry,h.apply_eigenvectorBasis,real_inner_smul_left,
    OrthonormalBasis.inner_eq_ite]
  simp [diag,mul_ite]

end TriangleReturn
