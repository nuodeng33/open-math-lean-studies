import KSFinalHlOptimal

namespace KSFinal
noncomputable section
namespace Helly
open Surface CellCost Dyadic.Fermat Dyadic.Fermat.Letter

open scoped Classical

variable {a : ℕ} {ι : Type}

variable {S : ι→Word} {n : ι→ℕ} {I : Finset ι}

theorem build_all (h : ∀ i∈I, Build a (S i) (n i)) :
    Build a (∑ i∈I,S i) (∑ i∈I,n i) := by
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty];exact .nil
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem tight_all (h : ∀ i∈I, Build a (S i) (n i)) (t : Value a) (ht : Test t) :
    goal a (∑ i∈I,S i) (∑ i∈I,n i) t ↔ ∀ i∈I,goal a (S i) (n i) t := by
  induction I using Finset.induction_on with
  | empty => simp [goal,signal_zero,score_zero]
  | @insert i I hi ih =>
    have h1 := h i (Finset.mem_insert_self _ _)
    have h2 := fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi,Finset.sum_insert hi,add_goal h1 (build_all h2) _ ht,
      ih h2,Finset.forall_mem_insert]

theorem batch_iff (h : ∀ i∈I, Build a (S i) (n i)) :
    Best a (∑ i∈I,S i) (∑ i∈I,n i) ↔
      Shared (fun i => goal a (S i) (n i)) I := by
  rw [optimal (build_all h)]
  exact exists_congr fun t => and_congr_right (tight_all h t)

theorem additivity (h : ∀ i∈I, Best a (S i) (n i)) :
    Best a (∑ i∈I,S i) (∑ i∈I,n i) ↔
    ∀ J⊆I, J.card≤max 2 a → Best a (∑ i∈J,S i) (∑ i∈J,n i) := by
  have he : ∀ i∈I, Build a (S i) (n i) := fun i hi => (h i hi).1
  have hr := fun i hi => optimal_locked (h i hi)
  rw [batch_iff he,shared_iff hr]
  exact forall_congr' fun J => forall_congr' fun hj => forall_congr' fun _ =>
    (batch_iff (fun i hi => he i (hj hi))).symm

theorem small_failure (h : ∀ i∈I, Best a (S i) (n i))
    (hb : ¬Best a (∑ i∈I,S i) (∑ i∈I,n i)) :
    ∃ J⊆I, J.card≤max 2 a ∧ ∃ k < ∑ i∈J,n i, Build a (∑ i∈J,S i) k := by
  by_contra! hn
  apply hb
  rw [additivity h]
  intro J hj hc
  refine ⟨build_all (fun i hi => (h i (hj hi)).1),?_⟩
  intro m hm
  exact le_of_not_gt fun hh => hn J hj hc m hh hm

end Helly
end
end KSFinal
