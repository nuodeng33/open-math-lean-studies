module

public import Chapter10Speed0
public import Chapter10Speed1
public import Chapter10Speed2
public import Chapter10Speed3
public import Chapter10Speed5
public import Chapter10Speed6
public import Chapter10Speed7
public import Chapter10Speed10
public import Chapter10Speed11
public import Chapter10Speed15
public import Chapter10Speed20
public import Chapter10Speed21
public import Chapter10Speed22
public import Chapter10Speed23
public import Chapter10Speed25
public import Chapter10Speed26
public import Chapter10Speed27
public import Chapter10Speed30
public import Chapter10Speed31
public import Chapter10Speed35
public import Chapter10Speed40
public import Chapter10Speed41
public import Chapter10Speed42
public import Chapter10Speed43
public import Chapter10Speed45
public import Chapter10Speed46
public import Chapter10Speed47
public import Chapter10Speed50
public import Chapter10Speed51
public import Chapter10Speed55

@[expose] public section
namespace StructureCompetition.Physical45.Radial.FiveReduction
open Marks45 Transition45
noncomputable section

set_option maxHeartbeats 3000000 in
theorem all_velocity_tests (a b c : K) (ha : a ∈ scaleClasses)
    (hb : b ∈ markClasses) (hc : c ∈ markClasses) (n : b ≠ c) :
    ∃ j, pairLabel b c j ∧ pairTest a b c (pairValues j) := by
  simp only [scaleClasses, Finset.mem_insert, Finset.mem_singleton] at ha
  simp only [markClasses, Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases ha with rfl|rfl|rfl
  · rcases hb with rfl|rfl|rfl|rfl|rfl
    · rcases hc with rfl|rfl|rfl|rfl|rfl
      · exact False.elim (n rfl)
      · exact ⟨0, Or.inl ⟨rfl,rfl⟩, Fast0.radial_test⟩
      · exact ⟨1, Or.inl ⟨rfl,rfl⟩, Fast1.radial_test⟩
      · exact ⟨2, Or.inl ⟨rfl,rfl⟩, Fast2.radial_test⟩
      · exact ⟨3, Or.inl ⟨rfl,rfl⟩, Fast3.radial_test⟩
    · rcases hc with rfl|rfl|rfl|rfl|rfl
      · exact ⟨0, Or.inr ⟨rfl,rfl⟩, Fast0.radial_test.swap⟩
      · exact False.elim (n rfl)
      · exact ⟨4, Or.inl ⟨rfl,rfl⟩, Fast5.radial_test⟩
      · exact ⟨5, Or.inl ⟨rfl,rfl⟩, Fast6.radial_test⟩
      · exact ⟨6, Or.inl ⟨rfl,rfl⟩, Fast7.radial_test⟩
    · rcases hc with rfl|rfl|rfl|rfl|rfl
      · exact ⟨1, Or.inr ⟨rfl,rfl⟩, Fast1.radial_test.swap⟩
      · exact ⟨4, Or.inr ⟨rfl,rfl⟩, Fast5.radial_test.swap⟩
      · exact False.elim (n rfl)
      · exact ⟨7, Or.inl ⟨rfl,rfl⟩, Fast10.radial_test⟩
      · exact ⟨8, Or.inl ⟨rfl,rfl⟩, Fast11.radial_test⟩
    · rcases hc with rfl|rfl|rfl|rfl|rfl
      · exact ⟨2, Or.inr ⟨rfl,rfl⟩, Fast2.radial_test.swap⟩
      · exact ⟨5, Or.inr ⟨rfl,rfl⟩, Fast6.radial_test.swap⟩
      · exact ⟨7, Or.inr ⟨rfl,rfl⟩, Fast10.radial_test.swap⟩
      · exact False.elim (n rfl)
      · exact ⟨9, Or.inl ⟨rfl,rfl⟩, Fast15.radial_test⟩
    · rcases hc with rfl|rfl|rfl|rfl|rfl
      · exact ⟨3, Or.inr ⟨rfl,rfl⟩, Fast3.radial_test.swap⟩
      · exact ⟨6, Or.inr ⟨rfl,rfl⟩, Fast7.radial_test.swap⟩
      · exact ⟨8, Or.inr ⟨rfl,rfl⟩, Fast11.radial_test.swap⟩
      · exact ⟨9, Or.inr ⟨rfl,rfl⟩, Fast15.radial_test.swap⟩
      · exact False.elim (n rfl)
  · rcases hb with rfl|rfl|rfl|rfl|rfl
    · rcases hc with rfl|rfl|rfl|rfl|rfl
      · exact False.elim (n rfl)
      · exact ⟨0, Or.inl ⟨rfl,rfl⟩, Fast20.radial_test⟩
      · exact ⟨1, Or.inl ⟨rfl,rfl⟩, Fast21.radial_test⟩
      · exact ⟨2, Or.inl ⟨rfl,rfl⟩, Fast22.radial_test⟩
      · exact ⟨3, Or.inl ⟨rfl,rfl⟩, Fast23.radial_test⟩
    · rcases hc with rfl|rfl|rfl|rfl|rfl
      · exact ⟨0, Or.inr ⟨rfl,rfl⟩, Fast20.radial_test.swap⟩
      · exact False.elim (n rfl)
      · exact ⟨4, Or.inl ⟨rfl,rfl⟩, Fast25.radial_test⟩
      · exact ⟨5, Or.inl ⟨rfl,rfl⟩, Fast26.radial_test⟩
      · exact ⟨6, Or.inl ⟨rfl,rfl⟩, Fast27.radial_test⟩
    · rcases hc with rfl|rfl|rfl|rfl|rfl
      · exact ⟨1, Or.inr ⟨rfl,rfl⟩, Fast21.radial_test.swap⟩
      · exact ⟨4, Or.inr ⟨rfl,rfl⟩, Fast25.radial_test.swap⟩
      · exact False.elim (n rfl)
      · exact ⟨7, Or.inl ⟨rfl,rfl⟩, Fast30.radial_test⟩
      · exact ⟨8, Or.inl ⟨rfl,rfl⟩, Fast31.radial_test⟩
    · rcases hc with rfl|rfl|rfl|rfl|rfl
      · exact ⟨2, Or.inr ⟨rfl,rfl⟩, Fast22.radial_test.swap⟩
      · exact ⟨5, Or.inr ⟨rfl,rfl⟩, Fast26.radial_test.swap⟩
      · exact ⟨7, Or.inr ⟨rfl,rfl⟩, Fast30.radial_test.swap⟩
      · exact False.elim (n rfl)
      · exact ⟨9, Or.inl ⟨rfl,rfl⟩, Fast35.radial_test⟩
    · rcases hc with rfl|rfl|rfl|rfl|rfl
      · exact ⟨3, Or.inr ⟨rfl,rfl⟩, Fast23.radial_test.swap⟩
      · exact ⟨6, Or.inr ⟨rfl,rfl⟩, Fast27.radial_test.swap⟩
      · exact ⟨8, Or.inr ⟨rfl,rfl⟩, Fast31.radial_test.swap⟩
      · exact ⟨9, Or.inr ⟨rfl,rfl⟩, Fast35.radial_test.swap⟩
      · exact False.elim (n rfl)
  · rcases hb with rfl|rfl|rfl|rfl|rfl
    · rcases hc with rfl|rfl|rfl|rfl|rfl
      · exact False.elim (n rfl)
      · exact ⟨0, Or.inl ⟨rfl,rfl⟩, Fast40.radial_test⟩
      · exact ⟨1, Or.inl ⟨rfl,rfl⟩, Fast41.radial_test⟩
      · exact ⟨2, Or.inl ⟨rfl,rfl⟩, Fast42.radial_test⟩
      · exact ⟨3, Or.inl ⟨rfl,rfl⟩, Fast43.radial_test⟩
    · rcases hc with rfl|rfl|rfl|rfl|rfl
      · exact ⟨0, Or.inr ⟨rfl,rfl⟩, Fast40.radial_test.swap⟩
      · exact False.elim (n rfl)
      · exact ⟨4, Or.inl ⟨rfl,rfl⟩, Fast45.radial_test⟩
      · exact ⟨5, Or.inl ⟨rfl,rfl⟩, Fast46.radial_test⟩
      · exact ⟨6, Or.inl ⟨rfl,rfl⟩, Fast47.radial_test⟩
    · rcases hc with rfl|rfl|rfl|rfl|rfl
      · exact ⟨1, Or.inr ⟨rfl,rfl⟩, Fast41.radial_test.swap⟩
      · exact ⟨4, Or.inr ⟨rfl,rfl⟩, Fast45.radial_test.swap⟩
      · exact False.elim (n rfl)
      · exact ⟨7, Or.inl ⟨rfl,rfl⟩, Fast50.radial_test⟩
      · exact ⟨8, Or.inl ⟨rfl,rfl⟩, Fast51.radial_test⟩
    · rcases hc with rfl|rfl|rfl|rfl|rfl
      · exact ⟨2, Or.inr ⟨rfl,rfl⟩, Fast42.radial_test.swap⟩
      · exact ⟨5, Or.inr ⟨rfl,rfl⟩, Fast46.radial_test.swap⟩
      · exact ⟨7, Or.inr ⟨rfl,rfl⟩, Fast50.radial_test.swap⟩
      · exact False.elim (n rfl)
      · exact ⟨9, Or.inl ⟨rfl,rfl⟩, Fast55.radial_test⟩
    · rcases hc with rfl|rfl|rfl|rfl|rfl
      · exact ⟨3, Or.inr ⟨rfl,rfl⟩, Fast43.radial_test.swap⟩
      · exact ⟨6, Or.inr ⟨rfl,rfl⟩, Fast47.radial_test.swap⟩
      · exact ⟨8, Or.inr ⟨rfl,rfl⟩, Fast51.radial_test.swap⟩
      · exact ⟨9, Or.inr ⟨rfl,rfl⟩, Fast55.radial_test.swap⟩
      · exact False.elim (n rfl)

#print axioms all_velocity_tests
end
end StructureCompetition.Physical45.Radial.FiveReduction
