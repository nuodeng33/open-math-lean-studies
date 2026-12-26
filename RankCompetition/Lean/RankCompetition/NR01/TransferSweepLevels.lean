module

public import RankCompetition.NR01.TransferSweepRegular

/-! Counting subsets at a single level in the two opposite
orders. Neither boundedness nor a positive offset is required. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module
open scoped Classical

namespace RankCompetition.NR01.Transfer.Fibers
open Odd.Slice

variable {I V : Type*} [Fintype I] [Fintype V]
  {A P : V → Finset I} {d k : ℕ}

lemma level_count (hi : Identifies A P) (hp : ∀ x, P x ⊆ A x)
    (ha : ∀ x, (A x).card = d) (hk : k ≤ d) :
    ∑ x, (d-(P x).card).choose (d-k) ≤ (Fintype.card I).choose k := by
  let S := fun x => ((A x).powersetCard k).filter fun s => P x ⊆ s
  have hd : (↑(univ : Finset V) : Set V).PairwiseDisjoint S := by
    intro x _ y _ hne
    apply disjoint_left.mpr
    intro s hs ht
    obtain ⟨hs,h₁⟩ := mem_filter.mp hs
    obtain ⟨ht,h₂⟩ := mem_filter.mp ht
    exact hne (hi x y (h₁.trans (mem_powersetCard.mp ht).1)
      (h₂.trans (mem_powersetCard.mp hs).1))
  have hu : univ.biUnion S ⊆ univ.powersetCard k := by
    intro s hs
    obtain ⟨x,_,he⟩ := mem_biUnion.mp hs
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp (mem_filter.mp he).1).2⟩
  have he := card_le_card hu
  rw [card_biUnion hd,card_powersetCard,card_univ] at he
  have hs (x) : (S x).card = (d-(P x).card).choose (d-k) := by
    unfold S
    exact (interval_card (hp x) (hk.trans_eq (ha x).symm)).trans (by rw [ha])
  simpa only [hs] using he

def central (d k : ℕ) := (d/2).choose (d-k) + ((d+1)/2).choose (d-k)

lemma choose_step (t : ℕ) {i j : ℕ} (h : i ≤ j) :
    (i+1).choose t + j.choose t ≤ i.choose t + (j+1).choose t := by
  cases t with
  | zero => simp
  | succ t =>
    rw [Nat.choose_succ_succ,Nat.choose_succ_succ]
    simp only [Nat.succ_eq_add_one]
    have := Nat.choose_le_choose t h
    omega

lemma choose_halves (t i j : ℕ) (h : i ≤ j) :
    ((i+j)/2).choose t + ((i+j+1)/2).choose t ≤ i.choose t + j.choose t := by
  induction j generalizing i with
  | zero => have : i = 0 := by omega
            simp [this]
  | succ j ih =>
    by_cases he : j ≤ i
    · rw [show (i+(j+1))/2=i by omega,show (i+(j+1)+1)/2=j+1 by omega]
    have hh := (ih (i+1) (by omega)).trans (choose_step t (show i ≤ j by omega))
    rwa [show i+1+j=i+(j+1) by omega] at hh

lemma central_le {i d k : ℕ} (hi : i ≤ d) : central d k ≤ contribution d k i := by
  unfold central contribution
  rcases le_total (d-i) i with h|h
  · have he := choose_halves (d-k) _ _ h
    rwa [Nat.sub_add_cancel hi] at he
  have he := choose_halves (d-k) _ _ h
  rw [Nat.add_sub_of_le hi] at he
  exact he.trans_eq (add_comm _ _)

lemma two_levels (h : Reversible A) (ha : ∀ x, (A x).card = d) (hk : k ≤ d) :
    Fintype.card V * central d k ≤ 2*(Fintype.card I).choose k := by
  obtain ⟨P,hp,h₁,h₂⟩ := h
  have he := Nat.add_le_add (level_count h₁ hp ha hk)
    (level_count h₂ (fun _ => sdiff_subset) ha hk)
  rw [← sum_add_distrib,← two_mul] at he
  have hs (x) : (P x).card ≤ d := (card_le_card (hp x)).trans_eq (ha x)
  have ht (x) :
      central d k ≤ (d-(P x).card).choose (d-k)+(d-(A x \ P x).card).choose (d-k) := by
    rw [card_sdiff_of_subset (hp x),ha,Nat.sub_sub_self (hs x)]
    exact central_le (hs x)
  have hh := (sum_le_sum (s := univ) fun x _ => ht x).trans he
  simpa only [sum_const,card_univ,smul_eq_mul] using hh

theorem level_bound {m : ℕ} (h : ∀ d ≤ Fintype.card I, ∃ k ≤ d,
    2*(Fintype.card I).choose k < (m+1) * central d k) : SpaceBound I m := by
  intro W b
  by_cases he : Nonempty (Points W b)
  case neg => simp [Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp he)]
  obtain ⟨x⟩ := he
  obtain ⟨c,hc,hu⟩ := generic_bound x
  let d := finrank ℝ W
  have hd : d ≤ Fintype.card I := by
    simpa only [finrank_pi] using W.finrank_le
  obtain ⟨k,hk,hh⟩ := h d hd
  have hw := two_levels (vertices_reversible W c) (fun y => (hc.basis y.property).card) hk
  by_contra! ht
  exact hh.not_ge ((Nat.mul_le_mul_right _ (ht.trans_le hu)).trans hw)

end RankCompetition.NR01.Transfer.Fibers
