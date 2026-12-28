module

public import Pools.Exchange

@[expose] public section
namespace MultiplicationBudget.Pools
open Packing Finset
open scoped BigOperators
noncomputable section

variable {J T : Type} [Fintype J] [DecidableEq T]

def loss (p : J → T) := Fintype.card J - (univ.image p).card

def repeated (p : J → T) (j : J) := ∃ k, p k = p j ∧ j ≠ k

open Classical in
def affected (p : J → T) (B : Finset T) :=
  univ.filter fun j => p j ∈ B ∨ repeated p j

lemma affected_iff {p : J → T} {B : Finset T} {j : J} :
    j ∈ affected p B ↔ p j ∈ B ∨ repeated p j := by simp [affected]

lemma fiber_count (p : J → T) (B : Finset T) {t : T} (ht : t ∈ univ.image p) :
    ((affected p B).filter (fun j => p j=t)).card + 2 ≤
      2*(univ.filter fun j => p j=t).card + if t ∈ B then 1 else 0 := by
  have le := card_le_card (filter_subset_filter (fun j => p j=t) (subset_univ (affected p B)))
  rcases lt_or_ge 1 (univ.filter (fun j => p j=t)).card with many|few
  · omega
  obtain ⟨j,_,hj⟩ := mem_image.mp ht
  have pos := card_pos.mpr (show (univ.filter (fun j => p j=t)).Nonempty from
    ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩)
  split
  · omega
  next outside =>
    have eq : (affected p B).filter (fun j => p j=t) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨hit,eq⟩ := mem_filter.mp hi
      rcases affected_iff.mp hit with bad|⟨k,same,ne⟩
      · exact outside (eq ▸ bad)
      exact ne (card_le_one.mp few i (mem_filter.mpr ⟨mem_univ _,eq⟩)
        k (mem_filter.mpr ⟨mem_univ _,same.trans eq⟩))
    rw [eq,card_empty]
    omega

theorem affected_count (p : J → T) (B : Finset T) :
    (affected p B).card ≤ B.card + 2*loss p := by
  let R := univ.image p
  have sum := sum_le_sum (s := R) (fun t ht => fiber_count p B ht)
  have eq (S : Finset J) : S.card = ∑ t ∈ R, (S.filter fun j => p j=t).card :=
    card_eq_sum_card_fiberwise (fun j _ => mem_image.mpr ⟨j,mem_univ _,rfl⟩)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←eq,←Finset.mul_sum,←eq,
    Finset.sum_const,smul_eq_mul,Finset.sum_boole,Nat.cast_id,Finset.card_univ] at sum
  have le : (R.filter fun t => t ∈ B).card ≤ B.card :=
    card_le_card fun _ ht => (mem_filter.mp ht).2
  change (affected p B).card ≤ B.card + 2*(Fintype.card J-R.card)
  omega

end
end MultiplicationBudget.Pools
