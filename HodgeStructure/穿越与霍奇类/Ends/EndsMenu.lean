import EndsBook

open Finset SpectralMenu
open scoped Classical
noncomputable section
namespace EndCosts

def drop (n : ℕ) (i : Fin n) := (univ : Finset (Fin n)).erase i

theorem smaller (n : ℕ) (i : Fin n) :
    avoids (fun _ : Unit => (univ : Finset (Fin n))) (drop n i) := by
  intro _ h
  exact (notMem_erase i _) (h (mem_univ _))

theorem all_back (n : ℕ) (i j : Fin n)
    (h : avoids (fun _ : Unit => (univ : Finset (Fin n))) (drop n i ∪ drop n j)) :
    i = j := by
  by_contra he
  apply h ()
  intro a _
  rw [mem_union]
  by_cases hi : a = i
  · right
    exact mem_erase.mpr ⟨by rwa [hi],mem_univ _⟩
  · left
    exact mem_erase.mpr ⟨hi,mem_univ _⟩

theorem faces_cost (n : ℕ) (hn : 2 ≤ n) :
    ∃ (α : Type) (_fl : Fintype α) (w : α → Row (Fin n)),
     Fintype.card α = Cost n ∧
     (∀ i, ∑ t, w t i = 0) ∧
     (∀ I, Good w I ↔ I ≠ univ) ∧
     (letI : TopologicalSpace (faces w) := ⊥
      ∀ j : ℕ, 0 < j →
        Intrinsic (response (read w) (drop n)) j (if n ≤ j then 0 else 1)) := by
  let F := fun _ : Unit => (univ : Finset (Fin n))
  obtain ⟨w,hw,hc,ht⟩ := construct (drop n) F (by simpa [F] using hn)
    (fun _ _ _ => Subsingleton.elim _ _) (by omega) (smaller n) (all_back n)
  let j : Fin n := ⟨0,by omega⟩
  let : Nonempty (faces w) := ⟨⟨_,(hc (drop n j)).mpr (smaller n j)⟩⟩
  let : TopologicalSpace (faces w) := ⊥
  let : DiscreteTopology (faces w) := ⟨rfl⟩
  refine ⟨Table F,inferInstance,w,?_,hw,?_,?_⟩
  · rw [table_size]; simp [F]
  · intro I
    rw [hc]
    simp [avoids,F]
  · exact ht _ (read w) (real w) (fun _ => isClosed_discrete _)

theorem cost_three : Cost 3 = 4 := by decide
theorem cost_four : Cost 4 = 12 := by decide

end EndCosts
end