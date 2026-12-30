import KSFullRoofLocal

namespace KSRoof
open CategoryTheory CategoryTheory.Limits KSSite KSProjection KSExtZero
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSValuation (atLift)
open KSConductor (mapped)
open HomologicalComplex DerivedCategory
open scoped KSProbe
variable (k : Fin 6) (U : Domain) {A B P : CochainComplex Sheaves ℤ}

/-- Vanishing in the actual unbounded derived category. No assumption
on a representative of the roof or on injective objects is needed. -/
theorem derived (a : within k U A) (b : avoiding k U B) (f : Q.obj A ⟶ Q.obj B) : f=0 := by
  obtain ⟨P,s,h,g,w⟩ := DerivedCategory.right_fac f
  let := (DerivedCategory.isIso_Q_map_iff_quasiIso Sheaves s).mp h
  let := quasi k U s a
  have z := orthogonal k U (inclusion k U P ≫ g) b
  rw [←cancel_epi (Q.map (inclusion k U P ≫ s)),w,Functor.map_comp,
    Category.assoc,IsIso.hom_inv_id_assoc,←Functor.map_comp,z,Functor.map_zero,comp_zero]

theorem shifted (a : within k U A) (b : avoiding k U B) {n : ℤ}
    (f : ShiftedHom (Q.obj A) (Q.obj B) n) : f=0 := by
  have c : avoiding k U (B⟦n⟧) := fun p w i => b p w (i+n)
  change (f : Q.obj A ⟶ (Q.obj B)⟦n⟧)=0
  rw [←cancel_mono ((Q.commShiftIso n).inv.app B),zero_comp]
  exact derived k U a c _

end
end KSRoof