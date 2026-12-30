import KSFullJetStalkTest

namespace KSJet
open CategoryTheory CochainComplex.HomComplex
open scoped Matrix Manifold ContDiff
noncomputable section

open CategoryTheory.Limits DerivedCategory

universe u v w
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    {K L M : CochainComplex C ℤ} {n : ℤ}

def represented (α : Cocycle K L n) : ShiftedHom (Q.obj K) (Q.obj L) n :=
  (CohomologyClass.mk α).toShiftedHom

theorem zeroImplies [K.IsKProjective] (α : Cocycle K L n) (q : represented α=0) :
    α ∈ coboundaries K L n := by
  let f := Cocycle.equivHomShift.symm α
  have z : Q.map f=0 := by
    rw [←cancel_mono ((Q.commShiftIso n).hom.app L),zero_comp]
    exact q
  have r : (HomotopyCategory.quotient _ _).map f=0 := by
    apply (CochainComplex.IsKProjective.Qh_map_bijective K _).injective
    rw [Functor.map_zero,←cancel_mono ((quotientCompQhIso C).hom.app (L⟦n⟧)),
      quotientCompQhIso_hom_naturality,z,comp_zero,zero_comp]
  exact (CohomologyClass.toHom_mk_eq_zero_iff α).mp r

theorem yoneda (α : Cocycle K L 1) (β : Cocycle L M 1) :
    ShiftedHom.comp (represented α) (represented β) (show (1:ℤ)+1=2 by decide) =
      represented (α.comp β (by decide)) := by
  unfold represented
  rw [CohomologyClass.toShiftedHom_mk,CohomologyClass.toShiftedHom_mk,
    CohomologyClass.toShiftedHom_mk,←ShiftedHom.map_comp,
    Cocycle.shiftedHomComp_equivHomShift_symm,AddEquiv.apply_symm_apply]

theorem factors (α : Cocycle K L 1) (β : Cocycle L M 1)
    (h : represented (α.comp β (show (1:ℤ)+1=2 by decide)) ≠ 0) :
    represented α ≠ 0 ∧ represented β ≠ 0 := by
  rw [←yoneda] at h
  exact ⟨fun t => h (by rw [t,ShiftedHom.zero_comp]),fun t => h (by rw [t,ShiftedHom.comp_zero])⟩

end
end KSJet