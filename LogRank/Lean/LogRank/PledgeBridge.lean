module

public import LogRank.PledgeChart

/-! Any two observed certificates can be linked by changing at
most one common fixed answer per step. A full cube cover is unnecessary. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Pledge

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Echo Braid Latch Glide Literals Oracle
variable {X Y I J : Type} {f : X → Y → Bool} {a d h k m n r s t u R : ℕ}
variable {l : Fin r ↪ X} {C : I → Y → Bool} {g : Y → Bool} {D : Finset (Finset Y)}
variable {i : Fin r} {j z : J}

namespace Chart
variable (T : Chart J r k)

theorem adjacent (hr : 2*k < r) (hl : (T.conflict j z).card ≤ 1) :
    ∃ i, T.across i j z ∨ T.across i z j := by
  by_cases hh : (T.conflict j z).Nonempty
  · obtain ⟨i,hi⟩ := hh
    have he : ∀ x ∈ T.conflict j z, x = i := fun _ h => card_le_one.mp hl _ h _ hi
    have hn := (mem_filter.mp hi).2
    refine ⟨i,?_⟩
    cases hj : T.pts j i
    · refine .inl (T.link he (fun _ => hj) (fun _ => ?_))
      cases hz : T.pts z i
      · exact (hn (hj.trans hz.symm)).elim
      rfl
    have hs : ∀ x ∈ T.conflict z j, x = i := by
      intro x hx
      obtain ⟨hx',hx''⟩ := mem_filter.mp hx
      exact he _ (mem_filter.mpr ⟨by rwa [inter_comm],Ne.symm hx''⟩)
    refine .inr (T.link hs (fun _ => ?_) (fun _ => hj))
    cases hz : T.pts z i
    · rfl
    exact (hn (hj.trans hz.symm)).elim
  have ht := (card_union_le (T.use j) (T.use z)).trans (Nat.add_le_add (T.short _) (T.short _))
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card
    (show (T.use j ∪ T.use z).card < (univ : Finset (Fin r)).card by
      rw [card_univ,Fintype.card_fin];omega)
  exact ⟨i,.inl (T.link (fun x hx => (hh ⟨x,hx⟩).elim)
    (fun h => (hi (mem_union_left _ h)).elim) (fun h => (hi (mem_union_right _ h)).elim))⟩

theorem bridge (hi : i ∈ T.conflict j z) :
    ∃ p, (T.conflict j p).card ≤ 1 ∧ (T.conflict p z).card < (T.conflict j z).card := by
  let b x := if x = i then T.pts z x else if x ∈ T.use j then T.pts j x else T.pts z x
  have hh : (T.use j ∪ T.use z).card ≤ 2*k :=
    (card_union_le ..).trans (by rw [two_mul]; exact Nat.add_le_add (T.short _) (T.short _))
  obtain ⟨p,hp⟩ := T.full _ hh b
  refine ⟨p,?_,?_⟩
  · rw [← card_singleton i]
    apply card_le_card
    intro x hx
    obtain ⟨hm,hn⟩ := mem_filter.mp hx
    have h₁ := (mem_inter.mp hm).1
    apply mem_singleton.mpr
    by_contra he
    exact hn (by rw [hp _ (mem_union_left _ h₁)];simp [b,he,h₁])
  apply card_lt_card
  refine ⟨?_,fun hs => ?_⟩
  · intro x hx
    obtain ⟨hm,hn⟩ := mem_filter.mp hx
    have h₁ := (mem_inter.mp hm).2
    rw [hp _ (mem_union_right _ h₁)] at hn
    by_cases h₂ : x ∈ T.use j
    · have h₃ : x ≠ i := fun h => hn (by simp [b,h])
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨h₂,h₁⟩,by simpa [b,h₂,h₃] using hn⟩
    exact (hn (by simp [b,h₂])).elim
  have he := (mem_filter.mp (hs hi)).2
  exact he (by rw [hp _ (mem_union_right _ (mem_inter.mp (mem_filter.mp hi).1).2)];simp [b])

theorem connected {α : Type} (hr : 2*k < r) (F : J → α)
    (he : ∀ i j z, T.across i j z → F j = F z) (j z : J) : F j = F z := by
  have one {u v : J} (h : (T.conflict u v).card ≤ 1) : F u = F v := by
    obtain ⟨i,hh|hh⟩ := T.adjacent hr h
    · exact he i _ _ hh
    exact (he i _ _ hh).symm
  generalize h : (T.conflict j z).card = n
  induction n using Nat.strong_induction_on generalizing j with
  | ind n ih =>
    by_cases hn : n ≤ 1
    · exact one (h.le.trans hn)
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (T.conflict j z).card by omega)
    obtain ⟨p,hp,hp'⟩ := T.bridge hi
    exact (one hp).trans (ih _ (hp'.trans_eq h) _ rfl)

end Chart

end LogRank.Pledge
