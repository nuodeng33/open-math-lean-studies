module

public import TensorFrontiers.TR10.Cubic.Normalize.Stress

/-! An order derived from successive attachments through triangular faces. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Normalize

variable {ι κ : Type} [Fintype κ] [DecidableEq κ]

variable {α : Type} [Fintype α] [DecidableEq α]
    {V : Submodule ℂ (α → ℂ)} {p : κ → α → ℂ}
    {S : Finset κ} {N U : Finset α} {i : α} {o : α → ℕ}

def need : ℕ → ℕ
  | 0 => 0
  | n+1 => min 3 (n+1) + need n

theorem need_le (n : ℕ) : 3 * n ≤ need n + 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [need]
    by_cases hn : 2 ≤ n
    · omega
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> decide

def earlier (p : κ → α → ℂ) (S : Finset κ) (U : Finset α) (o : α → ℕ) (i : α) :=
  U.filter (fun j => o j ≤ o i ∧ pairedOn p S i j)

def Enough (p : κ → α → ℂ) (S : Finset κ) (U : Finset α) (o : α → ℕ) : Prop :=
  Set.InjOn o ↑U ∧ need U.card ≤ ∑ i ∈ U, min 3 (earlier p S U o i).card

omit [Fintype κ] [DecidableEq κ] [Fintype α] in
theorem extend_enough (h : Enough p S U o) (hi : i ∉ U)
    (hcard : min 3 (U.card+1) ≤ ((insert i U).filter (pairedOn p S i)).card) :
    ∃ l, Enough p S (insert i U) l := by
  let a := (∑ t ∈ U, o t) + 1
  let l := Function.update o i a
  have hl (t : α) (ht : t ∈ U) : l t = o t :=
    Function.update_of_ne (show t ≠ i by rintro rfl; exact hi ht) _ _
  have hlt (t : α) (ht : t ∈ U) : o t < a :=
    Nat.lt_succ_of_le (Finset.single_le_sum (f := o) (fun j _ => Nat.zero_le _) ht)
  have hli : l i = a := Function.update_self _ _ _
  refine ⟨l, ?_, ?_⟩
  · intro x hx y hy he
    rcases Finset.mem_insert.mp hx with rfl|hx'
    · rcases Finset.mem_insert.mp hy with rfl|hy'
      · rfl
      rw [hli, hl y hy'] at he
      exact ((hlt y hy').ne he.symm).elim
    rcases Finset.mem_insert.mp hy with rfl|hy'
    · rw [hli, hl x hx'] at he
      exact ((hlt x hx').ne he).elim
    rw [hl x hx', hl y hy'] at he
    exact h.1 hx' hy' he
  rw [card_insert_of_notMem hi, need, Finset.sum_insert hi]
  apply Nat.add_le_add
  · apply le_min (min_le_left _ _)
    apply le_trans hcard (Finset.card_le_card ?_)
    intro j hj
    obtain ⟨hju, hpair⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨hju, ?_, hpair⟩
    rcases Finset.mem_insert.mp hju with rfl | hju'
    · exact le_rfl
    rw [hl j hju', hli]
    exact (hlt j hju').le
  · apply le_trans h.2
    apply Finset.sum_le_sum
    intro t ht
    apply min_le_min_left
    apply Finset.card_le_card
    intro j hj
    obtain ⟨hju, hle, hpair⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_insert_of_mem hju, by rwa [hl j hju, hl t ht], hpair⟩

omit [Fintype κ] [DecidableEq κ] in
theorem attach_new (h : Region p S N) (ht : Tetra p V)
    {f : κ} (hf : f ∈ S) (hfU : supp (p f) ⊆ U) (hU : U ⊂ N) :
    ∃ i ∈ N, i ∉ U ∧ 3 ≤ ((insert i U).filter (pairedOn p S i)).card := by
  by_contra hbad
  have hnext (a b : κ) (ha : supp (p a) ⊆ U) (hb : b ∈ S)
      (hs : (supp (p b) \ supp (p a)).card ≤ 1) : supp (p b) ⊆ U := by
    intro i hi
    by_contra hn
    have hia : i ∈ supp (p b) \ supp (p a) :=
      mem_sdiff.mpr ⟨hi, fun e => hn (ha e)⟩
    have hsub : supp (p b) ⊆ (insert i U).filter (pairedOn p S i) := by
      intro j hj
      refine mem_filter.mpr ⟨?_, b, hb, in_supp.mp hi, in_supp.mp hj⟩
      by_cases hja : j ∈ supp (p a)
      · exact mem_insert_of_mem (ha hja)
      exact Finset.mem_insert.mpr (.inl (Finset.card_le_one.mp hs j
        (mem_sdiff.mpr ⟨hj,hja⟩) i hia))
    have hcard := Finset.card_le_card hsub
    rw [ht.four] at hcard
    exact hbad ⟨i, h.inside hb hi, hn, by omega⟩
  have hx (g : κ) (hg : g ∈ S) : supp (p g) ⊆ U := by
    have hp := h.paths f hf g hg
    clear hg
    induction hp with
    | refl => exact hfU
    | tail _ he ih => exact hnext _ _ ih he.1 he.2
  apply hU.2
  intro j hj
  obtain ⟨g,hg,hgj⟩ := (h.cover j).mp hj
  exact hx g hg (in_supp.mpr hgj)

omit [Fintype κ] [DecidableEq κ] in
theorem good_order (h : Region p S N) (ht : Tetra p V) : ∃ o, Enough p S N o := by
  obtain ⟨f,hf⟩ := h.active
  let P (U : Finset α) := (U ⊆ supp (p f) ∨ supp (p f) ⊆ U) ∧ ∃ o, Enough p S U o
  let F := N.powerset.filter P
  have hne : F.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), .inl (empty_subset _),
      0, ?_⟩⟩
    simp [Enough, need]
  obtain ⟨U, hu, hm⟩ := F.exists_max_image Finset.card hne
  obtain ⟨huN, hComp, o, hE⟩ := mem_filter.mp hu
  have hsub := mem_powerset.mp huN
  by_cases he : U = N
  · exact ⟨o, he ▸ hE⟩
  have hstrict : U ⊂ N := lt_of_le_of_ne hsub he
  have absurd_step (i : α) (hiN : i ∈ N) (hiU : i ∉ U)
      (hc : insert i U ⊆ supp (p f) ∨ supp (p f) ⊆ insert i U)
      (hi : min 3 (U.card+1) ≤ ((insert i U).filter (pairedOn p S i)).card) : False := by
    have hnew : insert i U ∈ F :=
      mem_filter.mpr ⟨mem_powerset.mpr (Finset.insert_subset hiN hsub),
        hc, extend_enough hE hiU hi⟩
    have hle := hm _ hnew
    rw [card_insert_of_notMem hiU] at hle
    omega
  exfalso
  by_cases hfu : supp (p f) ⊆ U
  · obtain ⟨i, hiN, hiU, hi⟩ := attach_new h ht hf hfu hstrict
    exact absurd_step i hiN hiU (.inr (Finset.Subset.trans hfu (subset_insert _ _)))
      ((min_le_left _ _).trans hi)
  obtain ⟨i, hi, hni⟩ := Finset.not_subset.mp hfu
  have hh := Finset.insert_subset hi (hComp.resolve_right hfu)
  refine absurd_step i (h.inside hf hi) hni (.inl hh) ?_
  rw [Finset.filter_true_of_mem (fun j hj => ⟨f,hf,in_supp.mp hi,in_supp.mp (hh hj)⟩),
    card_insert_of_notMem hni]
  exact min_le_right _ _

end TensorFrontiers.TR10.Cubic.Normalize
