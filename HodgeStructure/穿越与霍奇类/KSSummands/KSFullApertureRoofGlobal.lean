import KSFullApertureRoofLocal

namespace KSAperture
open CategoryTheory CategoryTheory.Limits Opposite
open scoped Matrix Manifold ContDiff
noncomputable section

open KSOctet (space Sheaves)
open scoped KSRealStalk KSOctet KSSlit
open HomologicalComplex DerivedCategory
variable (U : Domain) {A B P : CochainComplex Sheaves ℤ}

/-- Vanishing in the actual unbounded derived category. No assumption
on a representative of the roof or on injective objects is needed. -/
theorem derived (a : within U A) (b : avoiding U B) (f : Q.obj A ⟶ Q.obj B) : f=0 := by
  obtain ⟨P,s,h,g,w⟩ := DerivedCategory.right_fac f
  let := (DerivedCategory.isIso_Q_map_iff_quasiIso Sheaves s).mp h
  let := quasi U s a
  have z := orthogonal U (inclusion U P ≫ g) b
  rw [←cancel_epi (Q.map (inclusion U P ≫ s)),w,Functor.map_comp,
    Category.assoc,IsIso.hom_inv_id_assoc,←Functor.map_comp,z,Functor.map_zero,comp_zero]

theorem shifted (a : within U A) (b : avoiding U B) {n : ℤ}
    (f : ShiftedHom (Q.obj A) (Q.obj B) n) : f=0 := by
  have c : avoiding U (B⟦n⟧) := fun p w i => b p w (i+n)
  change (f : Q.obj A ⟶ (Q.obj B)⟦n⟧)=0
  rw [←cancel_mono ((Q.commShiftIso n).inv.app B),zero_comp]
  exact derived U a c _

end
end KSAperture