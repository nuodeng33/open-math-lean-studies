module

public import RankCompetition.NR01.TransferNearFlag

/-! Condition on a label of the distinguished triple. If the label
and its only neighbor are both absent, the other two labels of the
triple must be present, and their neighbors are also fixed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Conflicts

variable {I V : Type*} [DecidableEq I] [Fintype I] {A : V → Finset I}
  {W : Finset V} {g : Conflicts I} {D : Finset I} {i j : I}

omit [Fintype I] in
lemma State.force_all {s : Finset I} (h : g.State A W s) (T : Finset I)
    (hw : ∀ x ∈ W, T ⊆ A x) : g.State A W (s \ T.biUnion g.near) := by
  induction T using Finset.induction_on with
  | empty => simpa using h
  | insert a T ha ih =>
    rw [biUnion_insert,union_comm,Finset.sdiff_union_distrib,← Finset.sdiff_sdiff_left']
    exact (ih (fun x hx => (insert_subset_iff.mp (hw x hx)).2)).force a
      (fun x hx => (insert_subset_iff.mp (hw x hx)).1)

lemma Almost.bound_in (h : g.Almost A D) (hr : Reversible A)
    (hi : i ∈ D) (hw : ∀ x ∈ W, i ∈ A x) {d : ℕ} (hd : d ≤ (g.near i).card) :
    3*W.card ≤ budget (Fintype.card I - d) := by
  have e := (h.present hi hw).bound hr
  rw [card_sdiff_of_subset (subset_univ _),card_univ] at e
  exact e.trans (budget_mono (Nat.sub_le_sub_left hd _))

lemma Almost.bound_out (h : g.Almost A D) (hr : Reversible A)
    (hi : i ∈ D) (hw : ∀ x ∈ W, i ∉ A x) :
    3*W.card ≤ budget (Fintype.card I - 1) := by
  have e := (h.absent hi hw).bound hr
  rwa [card_erase_of_mem (mem_univ _),card_univ] at e

lemma Almost.bound_alt (h : g.Almost A D) (hr : Reversible A)
    (hi : i ∈ D) (hw : ∀ x ∈ W, i ∉ A x) (hj : ∀ x ∈ W, j ∈ A x)
    {d : ℕ} (hd : d ≤ (g.near j).card) :
    3*W.card ≤ budget (Fintype.card I - d) := by
  have e := ((h.absent hi hw).force j hj).bound_removed (R := g.near j) hr
    (disjoint_left.mpr (fun _ hg hz => (mem_sdiff.mp hz).2 hg))
  exact e.trans (budget_mono (Nat.sub_le_sub_left hd _))

lemma Almost.bound_none (h : g.Almost A D) (hr : Reversible A)
    (hi : i ∈ D) (hw : ∀ x ∈ W, ∀ j ∈ g.near i, j ∉ A x) :
    3*W.card ≤ budget (Fintype.card I - (D.biUnion g.near).card) := by
  have hx (x) (hx : x ∈ W) : D.erase i ⊆ A x := by
    rcases h.maximal x i with ⟨j,hj,he⟩ | he
    · exact (hw x hx j hj he).elim
    exact he.2
  have ha := h.absent hi (fun x hx => hw x hx _ (g.refl i))
  have hd : g.State A W ((univ.erase i) \ g.near i) := by
    have hfixed : ∀ x ∈ W, ∀ y ∈ W, ∀ k, k ∉ univ.erase i \ g.near i →
        (k ∈ A x ↔ k ∈ A y) := by
      intro x hx y hy k hk
      by_cases hn : k ∈ g.near i
      · simp [hw x hx k hn,hw y hy k hn]
      exact ha.fixed x hx y hy k (fun he => hk (mem_sdiff.mpr ⟨he,hn⟩))
    refine ⟨hfixed,ha.free,?_⟩
    intro x hx k hk
    obtain ⟨l,hl,he⟩ := ha.maximal _ hx _ (mem_sdiff.mp hk).1
    have hn : l ∉ g.near i := fun hu => hw _ hx l hu he
    exact ⟨l,mem_inter.mpr ⟨(mem_inter.mp hl).1,mem_sdiff.mpr ⟨(mem_inter.mp hl).2,hn⟩⟩,he⟩
  apply (hd.force_all _ hx).bound_removed hr
  apply disjoint_left.mpr
  intro k hk he
  obtain ⟨l,hl,hk⟩ := mem_biUnion.mp hk
  by_cases hn : l = i
  · subst l
    exact (mem_sdiff.mp (mem_sdiff.mp he).1).2 hk
  exact (mem_sdiff.mp he).2 (mem_biUnion.mpr ⟨l,mem_erase.mpr ⟨hn,hl⟩,hk⟩)

lemma Almost.internal [Fintype V] (h : g.Almost A D) {p q : I}
    (hp : p ∈ D) (hq : q ∈ D) (hn : p ≠ q) (he : q ∈ g.near p) :
    g.State A univ univ := by
  refine ⟨?_,fun x _ => h.free x,?_⟩
  · intro _ _ _ _ k hk
    exact (hk (mem_univ _)).elim
  intro x _ k _
  rcases h.maximal x k with ⟨l,hl,hm⟩ | ⟨_,hs⟩
  · exact ⟨l,mem_inter.mpr ⟨hl,mem_univ _⟩,hm⟩
  by_cases hkp : k = p
  · subst k
    exact ⟨q,mem_inter.mpr ⟨he,mem_univ _⟩,hs (mem_erase.mpr ⟨hn.symm,hq⟩)⟩
  by_cases hkq : k = q
  · subst k
    exact ⟨p,mem_inter.mpr ⟨g.symm he,mem_univ _⟩,hs (mem_erase.mpr ⟨hn,hp⟩)⟩
  exact (hn (h.free x p (hs (mem_erase.mpr ⟨Ne.symm hkp,hp⟩)) q
    (hs (mem_erase.mpr ⟨Ne.symm hkq,hq⟩)) he)).elim

end RankCompetition.NR01.Transfer.Conflicts
