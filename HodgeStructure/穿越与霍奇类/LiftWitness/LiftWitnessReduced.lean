import LiftWitnessLift

namespace LiftWitness

variable {H : ℕ → Type*} [∀ i, AddCommGroup (H i)]

/-- A coefficient supply representing the formal units, and the bound obtained
by pulling ordinary differentials to smooth parameters. -/
structure Input (H : ℕ → Type*) [∀ i, AddCommGroup (H i)]
    (K C : Type*) [AddCommGroup K] where
  restrict : K →+ Table H
  coeff : C → H 0
  allowed : AddSubgroup (H 0)
  image : ∀ y, y ∈ allowed ↔ ∃ c, coeff c = y
  bound : ∀ z i, (restrict z).val (i+2) 0 (i+1) ∈ allowed
  units : (ℕ → C) → K
  expand : ∀ g i, (restrict (units g)).val (i+2) 0 (i+1) = coeff (g i)

variable {K C : Type*} [AddCommGroup K] (p : Input H K C)

theorem expand_all (g : ℕ → C) :
    p.restrict (p.units g) = limits (p.coeff ∘ g) := by
  apply limits.symm.injective
  rw [AddEquiv.symm_apply_apply]
  exact funext (p.expand g)

theorem support (x : Table H) :
    observe p.allowed x = 0 ↔ ∃ z, p.restrict z = x := by
  constructor
  · intro h
    choose a ha using fun i => (p.image _).mp ((detect p.allowed _).mp h i)
    refine ⟨p.units a,?_⟩
    rw [expand_all]
    apply limits.symm.injective
    rw [AddEquiv.symm_apply_apply]
    exact funext ha
  · rintro ⟨z,rfl⟩
    exact (detect _ _).mpr (p.bound z)

theorem subtract (x y : Table H) : observe p.allowed x = observe p.allowed y ↔
    ∃ z, p.restrict z = x - y := by
  rw [← sub_eq_zero,← map_sub,support]

end LiftWitness
