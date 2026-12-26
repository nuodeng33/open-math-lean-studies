import TauCeti.AlgebraicTopology.Singular.Coefficients.PrimeField

/-! The coefficient step in Chapter 4 §4.7, independently of the
large types of the real Stiefel fiber. -/
namespace MultiplicationBudget.DropUnion
open CategoryTheory AlgebraicTopology
noncomputable section

abbrev prop47HInt24 :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) 24).obj (ModuleCat.of ℤ (ULift.{0} ℤ))

abbrev prop47HMod24 :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) 24).obj (ModuleCat.of ℤ (ULift.{0} (ZMod 2)))

theorem prop47_primitive_survives {Y : TopCat.{0}}
    (v : prop47HInt24.obj Y) (e : prop47HInt24.obj Y →+ ℤ) (hv : e v = 1) :
    (Y.singularHomologyReductionMod 2 24).hom v ≠ 0 := by
  intro h
  have hk : v ∈ LinearMap.ker (Y.singularHomologyReductionMod 2 24).hom := h
  rw [TopCat.ker_singularHomologyReductionMod] at hk
  obtain ⟨w,hw⟩ := hk
  rw [LinearMap.lsmul_apply, Nat.cast_smul_eq_nsmul] at hw
  have hu := congrArg e hw
  rw [map_nsmul,hv,nsmul_eq_mul] at hu
  norm_num at hu
  omega

theorem prop47_modTwo_naturality {X Y : TopCat.{0}} (f : X ⟶ Y)
    (u : prop47HInt24.obj X) :
    (Y.singularHomologyReductionMod 2 24).hom ((prop47HInt24.map f).hom u) =
    (prop47HMod24.map f).hom ((X.singularHomologyReductionMod 2 24).hom u) := by
  have h := (((singularHomologyFunctor (ModuleCat.{0} ℤ) 24).map
    (TauCeti.zmodCoefficientSequence.{0} 2).g)).naturality f
  exact congrArg (fun g : prop47HInt24.obj X ⟶ prop47HMod24.obj Y => g.hom u) h

theorem prop47_modTwo_of_primitive {X Y : TopCat.{0}} (f : X ⟶ Y)
    (u : prop47HInt24.obj X) (e : prop47HInt24.obj Y →+ ℤ)
    (hu : e ((prop47HInt24.map f).hom u) = 1) :
    (prop47HMod24.map f).hom ≠ 0 := by
  have h := prop47_primitive_survives _ e hu
  intro hz
  apply h
  rw [prop47_modTwo_naturality,hz,LinearMap.zero_apply]

#print axioms prop47HInt24
#print axioms prop47HMod24
#print axioms prop47_primitive_survives
#print axioms prop47_modTwo_naturality
#print axioms prop47_modTwo_of_primitive
end
end MultiplicationBudget.DropUnion
