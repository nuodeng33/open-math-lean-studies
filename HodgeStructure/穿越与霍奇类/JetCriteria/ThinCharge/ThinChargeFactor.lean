import ThinChargeRank

/-! Multiplicity and contraction data derived from a square-zero matrix.
Everything is over the complex numbers, with the usual conjugate transpose. -/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section
namespace ThinCharge.Packet

variable {X : Type} [Fintype X] [DecidableEq X]

theorem inner_exists (D : Matrix X X ℂ) :
    ∃ r : Matrix X X ℂ, D * r * D = D := by
  let f := D.mulVecLin
  obtain ⟨a,ha⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨b,hb⟩ := f.range.subtype.exists_leftInverse_of_injective f.range.ker_subtype
  let r := a.comp b
  have e : (f.comp r).comp f = f := by
    apply LinearMap.ext
    intro x
    change f (a (b (f.range.subtype (f.rangeRestrict x)))) = f x
    rw [← LinearMap.comp_apply b, hb, LinearMap.id_apply]
    change f.range.subtype (f.rangeRestrict (a (f.rangeRestrict x))) = f x
    rw [← LinearMap.comp_apply f.rangeRestrict, ha, LinearMap.id_apply]
    rfl
  refine ⟨r.toMatrix', ?_⟩
  have u := congrArg (fun v => LinearMap.toMatrix' v) e
  rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp,
    show f.toMatrix' = D from D.toMatrix'_mulVecLin] at u

theorem through (C : Matrix X X ℂ) :
    ∃ (A : Matrix X (Fin C.rank) ℂ) (B : Matrix (Fin C.rank) X ℂ), A * B = C := by
  let f := C.mulVecLin
  let H : f.range ≃ₗ[ℂ] (Fin C.rank → ℂ) :=
    LinearEquiv.ofFinrankEq _ _ (by
      rw [Module.finrank_pi, Fintype.card_fin]
      exact C.finrank_range_mulVecLin)
  let a := f.range.subtype.comp H.symm.toLinearMap
  let b := H.toLinearMap.comp f.rangeRestrict
  refine ⟨a.toMatrix', b.toMatrix', ?_⟩
  have ha : a.comp b = f := by
    apply LinearMap.ext
    intro x
    change f.range.subtype (H.symm (H (f.rangeRestrict x))) = f x
    rw [H.symm_apply_apply]
    rfl
  rw [← LinearMap.toMatrix'_comp, ha]
  exact C.toMatrix'_mulVecLin

end ThinCharge.Packet
