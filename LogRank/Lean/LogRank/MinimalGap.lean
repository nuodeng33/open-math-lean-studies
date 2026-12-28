module

public import LogRank.TriggerPrices

/-! Exhaustion of the minimal tests can be arbitrarily expensive.
One larger test has response rank at most one and match rank at most
two on the very same data. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Contexts.Selector

open Finset Address
variable {X : Type} [DecidableEq X] [Fintype X] {g : X → X → Bool}
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty X] {c : X ↪ (J → Bool)}

theorem joint_matches (J : Type) [DecidableEq J] (n : ℕ) :
    (bitMatrix (matchesAt (addr (J := J) (same (n := n))) together)).rank ≤ 2 := by
  have he : matchesAt (addr (J := J) (same (n := n))) together =
      fun x (p : Unit × Vertex n) => same x p.2 := by
    funext x p
    apply Bool.eq_iff_iff.mpr
    unfold matchesAt same
    simp only [decide_eq_true_eq]
    constructor
    · intro hh
      have hx := hh (Sum.inr x) (by simp [together])
      simpa [addr] using hx
    intro hh i hi
    obtain ⟨v,_,rfl⟩ := mem_image.mp hi
    simp [addr,hh]
  rw [he]
  exact (rank_pullInputs _ id _).trans (same_rank _)

theorem codes (n : ℕ) : Nonempty (Vertex n ↪ (Fin (height (2*n)) → Bool)) := by
  apply Function.Embedding.nonempty_of_card_le
  simpa [Vertex,Fintype.card_fun] using (lt_two_height (2*n)).le

theorem gap (n : ℕ) [NeZero n] :
    ∃ e : Vertex n ↪ (Fin (height (2*n)) → Bool),
      (bitMatrix (same (n := n))).rank ≤ 2 ∧
      (bitMatrix (full (read e) (addr same))).rank ≤ 3 ∧
      (∀ (K : Type) [Fintype K] (H : K → Finset (Fin (height (2*n)) ⊕ Vertex n)),
        (∀ k, ∃ v, Trigger (gates (read e) (word e) v) (H k)) →
        Describes same (addr same) (gates (read e) (word e)) H →
        n ≤ (bitMatrix (failures (gates (read e) (word e)) H)).rank) ∧
      Describes same (addr same) (gates (read e) (word e)) together ∧
      (bitMatrix (failures (gates (read e) (word e)) together)).rank ≤ 1 ∧
      (bitMatrix (matchesAt (addr (J := Fin (height (2*n))) (same (n := n))) together)).rank ≤ 2 ∧
      Changes same (addr same) (gates (read e) (word e)) := by
  obtain ⟨e⟩ := codes n
  have hr : (bitMatrix (full (read e) (addr same))).rank ≤ 3 :=
    (upper e same).trans (Nat.add_le_add_right (same_rank _) 1)
  refine ⟨e,same_rank _,hr,fun _ _ _ => costly,joint_describes e,joint_cost e,
    joint_matches _ _,?_⟩
  exact describes e (by simp [same])

end LogRank.Contexts.Selector
