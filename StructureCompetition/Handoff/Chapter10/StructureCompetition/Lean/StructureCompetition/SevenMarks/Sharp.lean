module

public import StructureCompetition.SevenMarks.ExampleData

/-! SEVEN-MARK-MAX §2. Exactly seven actual positions and genuine programs for every surviving pair. -/
@[expose] public section
namespace StructureCompetition.SevenMarks.Example
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

theorem test_ne (b : Bool) : (sample b).curve.rA ≠ 0 := by
  intro hz
  have v := (identity b 0).1
  rw [hz,eval_zero] at v
  exact guard b 0 (by linarith) (by norm_num [A])

theorem at_root (b : Bool) (x : ℝ) (hx : R b x = 0) : some x ∈ (sample b).actual := by
  rw [(sample b).exact (h b),(sample b).position_eq (h b)]
  change (sample b).curve.marked x
  let y := (sample b).curve
  have hp : 0 < y.atRow x 0 := by simp [y,row_eq,pos x]
  have ha : y.atRow x 1 ≠ 0 := by simp [y,row_eq,guard b x hx]
  obtain ⟨test,zero⟩ := identity b x
  rw [(y.tests x).1,hx,mul_zero] at test
  exact ⟨_,recover_left ((sample b).valid (h b)).1 hp ha test zero⟩

theorem seven (b : Bool) : (sample b).actual.Finite ∧ (sample b).actual.ncard = 7 := by
  let d := sample b
  have v := d.valid (h b)
  obtain ⟨fin,up⟩ := Curve.count_test (n := 6) (y := d.curve) (test_ne b)
    (fun _ ht => (Curve.test_roots v ht).1) (Curve.degrees v).1
    (fun hi => (Curve.smaller v hi).1)
  have eq : d.actual = d.curve.positions := (d.exact (h b)).trans (d.position_eq (h b))
  rw [← eq] at fin up
  obtain ⟨f,hf,he⟩ := roots b
  have sub : Set.range (fun i => some (f i)) ⊆ d.actual := by
    rintro _ ⟨i,rfl⟩
    exact at_root b _ (he i)
  have inj : Function.Injective (fun i => some (f i)) := fun _ _ w => hf.injective (Option.some.inj w)
  have lo := Set.ncard_le_ncard sub fin
  rw [Set.ncard_range_of_injective inj,Nat.card_fin] at lo
  exact ⟨fin,le_antisymm up lo⟩

theorem sharp (b : Bool) :
    (sample b).Y.Monic ∧ (sample b).Y.natDegree = 44 ∧
    (sample b).actual.Finite ∧ (sample b).actual.ncard = 7 ∧
    ∀ x ∈ (sample b).actual, ∀ y ∈ (sample b).actual, x ≠ y →
      ∃ S, Program initial 7 S ∧ (sample b).Y ∈ S := by
  obtain ⟨mon,deg⟩ := (sample b).output_degree (h b)
  obtain ⟨fin,card⟩ := seven b
  exact ⟨mon,deg,fin,card,(seven_bound (sample b) (h b) fin).2⟩

end
end StructureCompetition.SevenMarks.Example
