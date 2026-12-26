module

public import WitnessCodes.Signs

@[expose] public section
namespace MultiplicationBudget.WitnessCodes
open WitnessRows WitnessSampling Finset Module
noncomputable section

variable {h r : ℕ} {p : Fin r → Edge h} {a b c : Fin h}
  {F E : Finset (Fin r)} {i : Fin r}

/-- A subset E of F certifies reachability from a if every
endpoint of E has a signed expression in E. -/
def reach (p : Fin r → Edge h) (F : Finset (Fin r)) (a b : Fin h) :=
  ∃ E ⊆ F, signed p E a b ∧
    ∀ i ∈ E, signed p E a (p i).1 ∧ signed p E a (p i).2

lemma reach.refl (p : Fin r → Edge h) (F : Finset (Fin r)) (a : Fin h) :
    reach p F a a :=
  ⟨∅,empty_subset _,signed.refl ..,by simp⟩

lemma reach.step (seen : reach p F a (p i).1) (ok : i ∈ F) : reach p F a (p i).2 := by
  obtain ⟨E,sub,first,both⟩ := seen
  by_cases old : i ∈ E
  · exact ⟨E,sub,(both i old).2,both⟩
  have new := first.append old
  refine ⟨insert i E,insert_subset ok sub,new,?_⟩
  intro j hj
  rcases mem_insert.mp hj with rfl|hj
  · exact ⟨first.mono (subset_insert ..),new⟩
  exact ⟨(both j hj).1.mono (subset_insert ..),(both j hj).2.mono (subset_insert ..)⟩

lemma reach.previous (seen : reach p F a (p i).2) (ok : i ∈ F) : reach p F a (p i).1 := by
  obtain ⟨E,sub,second,both⟩ := seen
  by_cases old : i ∈ E
  · exact ⟨E,sub,(both i old).1,both⟩
  have new := second.back old
  refine ⟨insert i E,insert_subset ok sub,new,?_⟩
  intro j hj
  rcases mem_insert.mp hj with rfl|hj
  · exact ⟨new,second.mono (subset_insert ..)⟩
  exact ⟨(both j hj).1.mono (subset_insert ..),(both j hj).2.mono (subset_insert ..)⟩

def spans (p : Fin r → Edge h) (F : Finset (Fin r)) :=
  ∀ z : Fin h → ℚ, (∀ i ∈ F, z (p i).2 = z (p i).1) → ∀ i, z (p i).2 = z (p i).1

/-- The component indicator vanishes across every selected edge.
It therefore vanishes across any edge, giving a signed path identity. -/
theorem paths (h : spans p F) (i : Fin r) : signed p F (p i).1 (p i).2 := by
  classical
  let z := fun b => if reach p F (p i).1 b then (1:ℚ) else 0
  have test (j) (hj : j ∈ F) : z (p j).2 = z (p j).1 := by
    have hs : reach p F (p i).1 (p j).2 ↔ reach p F (p i).1 (p j).1 :=
      ⟨fun h => h.previous hj,fun h => h.step hj⟩
    unfold z
    rw [hs]
  have found : reach p F (p i).1 (p i).2 := by
    by_contra no
    have he := h z test i
    simp [z,no,reach.refl] at he
  obtain ⟨E,sub,w,_⟩ := found
  exact w.mono sub

end
end MultiplicationBudget.WitnessCodes
