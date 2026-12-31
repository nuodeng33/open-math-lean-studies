import TorelliSeparation

noncomputable section
namespace Torelli
open Module LinearMap

variable {H C ι : Type*} [AddCommGroup H] [Module ℚ H]
    [AddCommGroup C] [Module ℚ C]

/-- The nonzero vector in the rank-one measurement can vary with both the
functional and the boundary, absorbing any nonzero return multiplicity. -/
structure Test (H C : Type*) [AddCommGroup H] [Module ℚ H] [AddCommGroup C] [Module ℚ C] where
  E : Type
  D : Type
  [ge : AddCommGroup E]
  [me : Module ℚ E]
  [gd : AddCommGroup D]
  [md : Module ℚ D]
  classes : Submodule ℚ H
  family : (H →ₗ[ℚ] ℚ) → Frame E H D C
  realization : ∀ f, ∃ v, v ≠ 0 ∧ Reads (family f) f v
  common : ∀ f, LinearMap.range (sensed (family f)) = classes

attribute [instance] Test.ge Test.me Test.gd Test.md

def Silent (T : Test H C) (f : H →ₗ[ℚ] ℚ) :=
  ∀ x : T.E, (T.family f).abs x = 0 → (T.family f).g x = x

def MovesOld (T : Test H C) (f : H →ₗ[ℚ] ℚ) :=
  ∃ x : T.E, (T.family f).mark x = 0 ∧ (T.family f).g x ≠ x

theorem silent_test (T : Test H C) (f : H →ₗ[ℚ] ℚ) :
    Silent T f ↔ T.classes ≤ LinearMap.ker f := by
  obtain ⟨v,hv,hr⟩ := T.realization f
  rw [Silent,sees_none (T.family f) hr hv,T.common f]

theorem old_changes (T : Test H C) (f : H →ₗ[ℚ] ℚ) {a : H}
    (hp : (T.family f).res a = 0) (hne : f a ≠ 0) : MovesOld T f := by
  obtain ⟨v,hv,hr⟩ := T.realization f
  exact (action_detects _ hr hv).mpr ⟨a,hp,hne⟩

variable (A : Submodule ℚ H) (F : ι → Test H C)

theorem missing_direction (sub : ∀ i, (F i).classes ≤ A)
    (primitive : ∀ i f a, a ∈ A → ((F i).family f).res a = 0) :
    (⨆ i, (F i).classes) ≠ A ↔
    ∃ f : H →ₗ[ℚ] ℚ, (∃ a ∈ A, f a ≠ 0) ∧
      ∀ i, MovesOld (F i) f ∧ Silent (F i) f := by
  rw [gap_test A (fun i => (F i).classes) sub]
  constructor
  · rintro ⟨f,⟨a,ha,hf⟩,h⟩
    exact ⟨f,⟨a,ha,hf⟩, fun i => ⟨old_changes (F i) f (primitive i f a ha) hf,
      (silent_test _ f).mpr (h i)⟩⟩
  · rintro ⟨f,ha,h⟩
    exact ⟨f,ha,fun i => (silent_test _ f).mp (h i).2⟩

theorem full_detection (sub : ∀ i, (F i).classes ≤ A) :
    (⨆ i, (F i).classes) = A ↔
    ∀ f : H →ₗ[ℚ] ℚ, (∃ a ∈ A, f a ≠ 0) → ∃ i, ¬ Silent (F i) f := by
  have eqv : (⨆ i, (F i).classes) = A ↔ A ≤ ⨆ i, (F i).classes :=
    ⟨fun e => e.ge,fun h => le_antisymm (iSup_le sub) h⟩
  rw [eqv,span_by_tests]
  simp_rw [silent_test]

end Torelli
