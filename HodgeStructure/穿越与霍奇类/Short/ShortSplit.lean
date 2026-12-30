import ShortTrace
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

open Matrix Module MeasureTheory Set Finset
namespace TestCost
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

structure Split (Q : Matrix ι ι ℤ) (C : Matrix κ ι ℤ) (D : Matrix ι κ ℤ) : Prop where
  back : C * D = 1
  recovers : Q * D * C = Q
  ker : ∀ x : ι → ℤ, Q *ᵥ x = 0 → C *ᵥ x = 0

theorem split_coordinates {Q : Matrix ι ι ℤ} (hn : Q ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∃ (C : Matrix (Fin n) ι ℤ) (D : Matrix ι (Fin n) ℤ), Split Q C D := by
  let f := Q.mulVecLin
  let M := LinearMap.range f
  let n := finrank ℤ M
  let e : M ≃ₗ[ℤ] (Fin n → ℤ) := (finBasis ℤ M).equivFun
  let c := e.toLinearMap.comp f.rangeRestrict
  have hc : Function.Surjective c := by
    intro y
    obtain ⟨w,hw⟩ := e.surjective y
    obtain ⟨x,hx⟩ := w.property
    exact ⟨x, (congrArg e (show f.rangeRestrict x = w from Subtype.ext hx)).trans hw⟩
  obtain ⟨d,hd⟩ := c.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hc)
  have h1 := congrArg LinearMap.toMatrix' hd
  rw [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_id] at h1
  have h2 : (f.comp d).comp c = f := by
    apply LinearMap.ext
    intro x
    have ht : c (d (c x)) = c x := DFunLike.congr_fun hd (c x)
    exact congrArg Subtype.val (show f.rangeRestrict (d (c x)) = f.rangeRestrict x from
      e.injective ht)
  have he := congrArg LinearMap.toMatrix' h2
  simp only [LinearMap.toMatrix'_comp,f,Matrix.toMatrix'_mulVecLin] at he
  have hu : 0 < n := by
    by_contra! h0
    have hz : IsEmpty (Fin n) := by rw [Nat.eq_zero_of_le_zero h0]; infer_instance
    apply hn
    rw [← he]
    ext i j
    simp [Matrix.mul_apply]
  refine ⟨n,hu,_,_,h1,he,?_⟩
  intro x hx
  rw [LinearMap.toMatrix'_mulVec]
  exact (congrArg e (show f.rangeRestrict x = 0 from Subtype.ext hx)).trans (map_zero e)

omit [DecidableEq ι]
variable {Q : Matrix ι ι ℤ} {C : Matrix κ ι ℤ} {D : Matrix ι κ ℤ}

theorem reflected (hs : Q.IsSymm) (h : Split Q C D) :
    Cᵀ * Dᵀ * Q = Q := by
  have e := congrArg Matrix.transpose h.recovers
  rwa [transpose_mul,transpose_mul,hs.eq,← Matrix.mul_assoc] at e

theorem rewrite_form (hs : Q.IsSymm) (h : Split Q C D) :
    Cᵀ * (Dᵀ * Q * D) * C = Q := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,reflected hs h,h.recovers]

theorem nonsingular (hs : Q.IsSymm) (h : Split Q C D) :
    (Dᵀ * Q * D).det ≠ 0 := by
  intro hd
  obtain ⟨x,hx,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  apply hx
  have hk : Q *ᵥ (D *ᵥ x) = 0 := by
    have h1 := congrArg (Cᵀ *ᵥ ·) he
    rwa [mulVec_zero,mulVec_mulVec,← Matrix.mul_assoc,← Matrix.mul_assoc,
       reflected hs h,← mulVec_mulVec] at h1
  have hl := h.ker _ hk
  rwa [mulVec_mulVec,h.back,one_mulVec] at hl

end
end TestCost
