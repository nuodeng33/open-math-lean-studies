module

public import RankCompetition.NR01.TransferConflict

/-! Complete independent sets before branching. Distinct original
supports that conflict across a pair stay distinct under completion. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Conflicts

variable {I V : Type*} [DecidableEq I] [Fintype I] [Fintype V]
  {A : V → Finset I} {g : Conflicts I}

def Independent (g : Conflicts I) (s : Finset I) :=
  ∀ i ∈ s, ∀ j ∈ s, j ∈ g.near i → i = j

def TriangleFree (g : Conflicts I) :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → j ∈ g.near i → k ∈ g.near i → k ∉ g.near j

def CrossedSupports (g : Conflicts I) (A : V → Finset I) :=
  ∀ x y, x ≠ y → ∃ i ∈ A x, ∃ j ∈ A y, i ≠ j ∧ j ∈ g.near i

omit [Fintype V] in
lemma Independent.extend {t : Finset I} (h : g.Independent t) :
    ∃ s, t ⊆ s ∧ g.Independent s ∧ ∀ i, ∃ j ∈ g.near i, j ∈ s := by
  let R := (univ : Finset (Finset I)).filter fun s => t ⊆ s ∧ g.Independent s
  obtain ⟨s,hs,hm⟩ := exists_max_image R card ⟨t,mem_filter.mpr ⟨mem_univ _,Subset.refl _,h⟩⟩
  obtain ⟨ht,he⟩ := (mem_filter.mp hs).2
  refine ⟨s,ht,he,?_⟩
  intro i
  by_contra! hn
  have hi : i ∉ s := hn i (g.refl i)
  have hf : g.Independent (insert i s) := by
    intro a ha b hb hne
    rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
    · rfl
    · exact (hn _ hne hb').elim
    · exact (hn _ (g.symm hne) ha').elim
    exact he a ha' b hb' hne
  have hu := hm (insert i s) (mem_filter.mpr ⟨mem_univ _,ht.trans (subset_insert _ _),hf⟩)
  rw [card_insert_of_notMem hi] at hu
  omega

lemma completion (h : ∀ x, g.Independent (A x)) :
    ∃ B, g.State B univ univ ∧ ∀ x, A x ⊆ B x := by
  choose B hb hi hm using fun x => (h x).extend
  refine ⟨B,⟨fun _ _ _ _ i h => (h (mem_univ _)).elim,fun x _ => hi x,?_⟩,hb⟩
  intro x _ i _
  obtain ⟨j,hj,hj'⟩ := hm x i
  exact ⟨j,mem_inter.mpr ⟨hj,mem_univ _⟩,hj'⟩

lemma CrossedSupports.injective {B : V → Finset I} (h : g.CrossedSupports A)
    (hs : g.State B univ univ) (hb : ∀ x, A x ⊆ B x) : Function.Injective B := by
  intro x y he
  by_contra hn
  obtain ⟨i,hi,j,hj,hne,hij⟩ := h x y hn
  exact hne (hs.free y (mem_univ _) i (he ▸ hb x hi) j (hb y hj) hij)

omit [Fintype I] [Fintype V] in
lemma TriangleFree.sparse (h : g.TriangleFree) {s : Finset I} {i}
    (hi : i ∈ s) : ¬g.settled s i := by
  intro hs
  obtain ⟨j,k,hij,hik,hjk,he⟩ := pair_of_three hi hs.1
  have hj : j ∈ g.neighbors s i := by rw [he];simp
  have hk : k ∈ g.neighbors s i := by rw [he];simp
  have ht : k ∈ g.neighbors s j := by rw [hs.2 _ hj];exact hk
  exact h i j k hij hik hjk (mem_inter.mp hj).1 (mem_inter.mp hk).1 (mem_inter.mp ht).1

omit [Fintype I] [Fintype V] in
lemma TriangleFree.count (h : g.TriangleFree) (hinj : Function.Injective A)
    {W : Finset V} {s : Finset I} (hs : g.State A W s) :
    3 * W.card ≤ budget s.card := by
  suffices hh : ∀ m : ℕ, ∀ (U : Finset V) (t : Finset I), t.card = m →
      g.State A U t → 3*U.card ≤ budget t.card from hh _ W s rfl hs
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro U t he ht
    have hsmall : g.Smaller A t := by
      intro U' t' hlt h'
      exact ih t'.card (hlt.trans_eq he) U' t' rfl h'
    rcases t.eq_empty_or_nonempty with rfl|hu
    · have hc : U.card ≤ 1 := by
        apply card_le_one.mpr
        intro x hx y hy
        apply hinj
        ext i
        exact ht.fixed _ hx _ hy i (notMem_empty i)
      simpa [budget] using hc
    obtain ⟨i,hi,hm⟩ := t.exists_min_image (fun k => (g.neighbors t k).card) hu
    have hmin (j) (hj : j ∈ g.neighbors t i) :
        (g.neighbors t i).card ≤ (g.neighbors t j).card := hm j (g.neighbors_sub _ _ hj)
    by_cases he' : (g.neighbors t i).card = 3
    · exact ht.three hsmall hi (h.sparse hi) hmin he'
    exact ht.ordinary hsmall hi hmin he'

theorem TriangleFree.bound (h : g.TriangleFree) (hi : ∀ x, g.Independent (A x))
    (ha : g.CrossedSupports A) : Fintype.card V ^ 2 ≤ 2 ^ Fintype.card I := by
  obtain ⟨B,hb,he⟩ := completion hi
  simpa using budget_limit (h.count (ha.injective hb he) hb)

end RankCompetition.NR01.Transfer.Conflicts
