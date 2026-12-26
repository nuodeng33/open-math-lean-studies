module

public import RankCompetition.NR01.TransferCondition

/-! Cardinal estimates for a branch in which a member of the
exceptional set is absent. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Conflicts

variable {I V : Type*} [DecidableEq I] {A : V → Finset I} {W U : Finset V}
  {s t D R : Finset I} {g : Conflicts I} {i j : I}

lemma State.drop_set (h : g.State A W s) (R : Finset I)
    (hw : ∀ x ∈ W, ∀ k ∈ R, k ∉ A x) : g.State A W (s \ R) := by
  constructor
  · intro x hx y hy k hk
    by_cases he : k ∈ R
    · simp [hw x hx k he,hw y hy k he]
    exact h.fixed x hx y hy k (fun hv => hk (mem_sdiff.mpr ⟨hv,he⟩))
  · exact h.free
  intro x hx k hk
  obtain ⟨l,hl,he⟩ := h.maximal _ hx _ (mem_sdiff.mp hk).1
  have hn : l ∉ R := fun hu => hw x hx l hu he
  exact ⟨l,mem_inter.mpr ⟨(mem_inter.mp hl).1,mem_sdiff.mpr ⟨(mem_inter.mp hl).2,hn⟩⟩,he⟩

lemma State.decreased (h : g.State A W t) (hr : Reversible A) (hs : t ⊆ s)
    (hR : R ⊆ s) (hp : Disjoint R t) {d : ℕ} (hd : d ≤ R.card) :
    3*W.card ≤ budget (s.card-d) := by
  have h₀ := card_le_card (union_subset hR hs)
  rw [card_union_of_disjoint hp] at h₀
  exact (h.bound hr).trans (budget_mono (by omega))

lemma Extra.missing_one (h : g.Extra A W s D) (hr : Reversible A)
    (hi : i ∈ D) (hu : U ⊆ W) (hp : ∀ x ∈ U, i ∉ A x) (hj : ∀ x ∈ U, j ∈ A x)
    {d : ℕ} (hd : d ≤ (insert i (g.neighbors s j)).card) :
    3*U.card ≤ budget (s.card-d) := by
  apply ((h.missing hi hu hp).force j hj).decreased hr
    (sdiff_subset.trans (erase_subset _ _)) (insert_subset (h.inside hi) (g.neighbors_sub _ _)) _ hd
  apply disjoint_left.mpr
  intro k hk ht
  obtain ⟨hk',hn⟩ := mem_sdiff.mp ht
  rcases mem_insert.mp hk with rfl | hj
  · exact (mem_erase.mp hk').1 rfl
  exact hn (mem_inter.mp hj).1

lemma Extra.missing_none (h : g.Extra A W s D) (hr : Reversible A)
    (hi : i ∈ D) (hu : U ⊆ W) (hp : ∀ x ∈ U, ∀ j ∈ g.neighbors s i, j ∉ A x)
    {d : ℕ} (hd : d ≤ (D ∪ g.neighbors s i).card) :
    3*U.card ≤ budget (s.card-d) := by
  have hx (x) (hx : x ∈ U) : D.erase i ⊆ A x := by
    rcases h.maximal _ (hu hx) i (h.inside hi) with ⟨j,hj,he⟩ | he
    · exact (hp x hx j hj he).elim
    exact he.2
  have hs := ((h.missing hi hu (fun x hx => hp x hx _ (g.neighbors_mem (h.inside hi)))).force_all
    _ hx).drop_set _ hp
  apply hs.decreased hr (sdiff_subset.trans (sdiff_subset.trans (erase_subset _ _)))
    (union_subset h.inside (g.neighbors_sub _ _)) _ hd
  apply disjoint_left.mpr
  intro k hk ht
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp ht
  have he := (mem_erase.mp (mem_sdiff.mp h₁).1).1
  exact (mem_sdiff.mp h₁).2 (mem_biUnion.mpr
    ⟨k,mem_erase.mpr ⟨he,(mem_union.mp hk).resolve_right h₂⟩,g.refl _⟩)

lemma large_arithmetic {a b m : ℕ} (hm : 4 ≤ m)
    (ha : 4*a ≤ budget (m-4+1)) (hb : 4*b ≤ budget m) :
    4*(a+b) ≤ budget (m+1) := by
  have hx := budget_add_two (m-3)
  have hy := budget_add_two (m-2)
  have hz := budget_add_two (m-1)
  rw [show m-3+2=m-1 by omega] at hx
  rw [show m-2+2=m by omega] at hy
  rw [show m-1+2=m+1 by omega] at hz
  rw [show m-4+1=m-3 by omega] at ha
  have ht := (budget_consecutive (m-3)).2
  rw [show m-3+1=m-2 by omega] at ht
  omega

lemma pair_arithmetic {a b m : ℕ} (hm : 4 ≤ m)
    (ha : 4*a ≤ budget (m-2+1)) (hb : 4*b ≤ budget (m-2+1)) :
    4*(a+b) ≤ budget (m+1) := by
  have hx := budget_add_two (m-2+1)
  rw [show m-2+1+2=m+1 by omega] at hx
  omega

lemma two_arithmetic {a b c m : ℕ} (hm : 5 ≤ m)
    (ha : 4*a ≤ budget (m-2+1)) (hb : 3*b ≤ budget (m-3)) (hc : 3*c ≤ budget (m-5)) :
    4*(a+(b+c)) ≤ budget (m+1) := by
  have hx := budget_add_two (m-5)
  have hy := budget_add_two (m-3)
  have hz := budget_add_two (m-1)
  rw [show m-5+2=m-3 by omega] at hx
  rw [show m-3+2=m-1 by omega] at hy
  rw [show m-1+2=m+1 by omega] at hz
  rw [show m-2+1=m-1 by omega] at ha
  omega

lemma three_arithmetic {a b c m : ℕ} (hm : 4 ≤ m)
    (ha : 4*a ≤ budget (m-3+1)) (hb : 3*b ≤ budget (m-3)) (hc : 3*c ≤ budget (m-4)) :
    4*(a+(b+c)) ≤ budget (m+1) := by
  have hx := budget_add_two (m-4)
  have hy := budget_add_two (m-3)
  have hz := budget_add_two (m-1)
  rw [show m-4+2=m-2 by omega] at hx
  rw [show m-3+2=m-1 by omega] at hy
  rw [show m-1+2=m+1 by omega] at hz
  rw [show m-3+1=m-2 by omega] at ha
  have ht := (budget_consecutive (m-4)).1
  rw [show m-4+1=m-3 by omega] at ht
  omega

end RankCompetition.NR01.Transfer.Conflicts
