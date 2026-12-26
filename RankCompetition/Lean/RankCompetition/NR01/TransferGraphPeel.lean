module

public import RankCompetition.NR01.TransferGraph
public import RankCompetition.NR01.TransferGraphCost

/-! Branching on a minimum closed neighborhood outside the isolated
triangles. For a three-element neighborhood one branch can be refined
to delete a fourth label. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Conflicts

variable {I V : Type*} [DecidableEq I] {A : V → Finset I}
  {W : Finset V} {s : Finset I} {g : Conflicts I} {i j : I}

lemma pair_of_three (hi : i ∈ s) (hn : (g.neighbors s i).card = 3) :
    ∃ u w, i ≠ u ∧ i ≠ w ∧ u ≠ w ∧ g.neighbors s i = {i,u,w} := by
  have h := card_erase_add_one (g.neighbors_mem hi)
  obtain ⟨u,w,hne,he⟩ := card_eq_two.mp
    (show ((g.neighbors s i).erase i).card = 2 by omega)
  have hu : i ≠ u := by
    intro heq
    exact notMem_erase i (g.neighbors s i) (by rw [he,heq]; simp)
  have hw : i ≠ w := by
    intro heq
    exact notMem_erase i (g.neighbors s i) (by rw [he,heq]; simp)
  exact ⟨u,w,hu,hw,hne,by rw [← he, insert_erase (g.neighbors_mem hi)]⟩

lemma closed_triangle (hi : i ∈ s) {u w : I}
    (he : g.neighbors s i = {i,u,w}) (hn : (g.neighbors s i).card = 3)
    (hu : (g.neighbors s u).card = 3) (hw : (g.neighbors s w).card = 3)
    (ha : u ∈ g.near w) : g.settled s i := by
  have eu : u ∈ g.neighbors s i := by rw [he];simp
  have ew : w ∈ g.neighbors s i := by rw [he];simp
  have us := g.neighbors_sub _ _ eu
  have ws := g.neighbors_sub _ _ ew
  have hu' : g.neighbors s i = g.neighbors s u := by
    apply eq_of_subset_of_card_le _ (by omega)
    rw [he]
    exact insert_subset (neighbors_swap hi eu) (insert_subset (g.neighbors_mem us)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨g.symm ha,ws⟩)))
  have hw' : g.neighbors s i = g.neighbors s w := by
    apply eq_of_subset_of_card_le _ (by omega)
    rw [he]
    exact insert_subset (neighbors_swap hi ew) (insert_subset (mem_inter.mpr ⟨ha,us⟩)
      (singleton_subset_iff.mpr (g.neighbors_mem ws)))
  refine ⟨hn,?_⟩
  intro j hj
  rw [he] at hj
  simp only [mem_insert,mem_singleton] at hj
  rcases hj with rfl|rfl|rfl
  · rfl
  · exact hu'.symm
  exact hw'.symm

def Smaller (g : Conflicts I) (A : V → Finset I) (s : Finset I) :=
  ∀ (W' : Finset V) (s' : Finset I), s'.card < s.card → g.State A W' s' →
    3*W'.card ≤ budget s'.card

lemma State.branch (h : g.State A W s) (ih : g.Smaller A s) (hi : i ∈ s) {d : ℕ}
    (hd : d ≤ (g.neighbors s i).card) :
    3*(restrictVertices A W i).card ≤ budget (s.card-d) := by
  have hp := ih _ _ (g.drop_lt hi) (h.cut i)
  rw [drop_card] at hp
  exact hp.trans (budget_mono (Nat.sub_le_sub_left hd _))

lemma State.ordinary (h : g.State A W s) (ih : g.Smaller A s) (hi : i ∈ s)
    (hmin : ∀ j ∈ g.neighbors s i, (g.neighbors s i).card ≤ (g.neighbors s j).card)
    (hne : (g.neighbors s i).card ≠ 3) :
    3*W.card ≤ budget s.card := by
  let B := g.neighbors s i
  have hsub : W ⊆ B.biUnion (restrictVertices A W) := by
    intro x hx
    obtain ⟨j,hj,he⟩ := h.maximal x hx _ hi
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hx,he⟩⟩
  have hm (j) (hj : j ∈ B) : 3*(restrictVertices A W j).card ≤ budget (s.card-B.card) :=
    h.branch ih (g.neighbors_sub _ _ hj) (hmin _ hj)
  calc
    _ ≤ 3 * ∑ j ∈ B, (restrictVertices A W j).card :=
      Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ j ∈ B, 3*(restrictVertices A W j).card := mul_sum ..
    _ ≤ ∑ _ ∈ B, budget (s.card-B.card) := sum_le_sum hm
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      exact budget_branch (card_le_card (g.neighbors_sub _ _)) hne

lemma cover_three {B C D : Finset V} (h : W ⊆ B ∪ C ∪ D) :
    W.card ≤ B.card + C.card + D.card := by
  exact (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

lemma State.three_cover (h : g.State A W s) (hi : i ∈ s) {u w : I}
    (he : g.neighbors s i = {i,u,w}) : W.card ≤
      (restrictVertices A W i).card + (restrictVertices A W u).card +
        (restrictVertices A W w).card := by
  apply cover_three
  intro x hx
  obtain ⟨j,hj,hv⟩ := h.maximal x hx _ hi
  rw [he] at hj
  simp only [mem_insert,mem_singleton] at hj
  rcases hj with rfl|rfl|rfl <;> simp [restrictVertices,hx,hv]

lemma State.third_small (h : g.State A W s) (ih : g.Smaller A s) (hi : i ∈ s)
    {u w : I} (hu : u ∈ s) (_hw : w ∈ s)
    (he : g.neighbors s i = {i,u,w}) (hne : i ≠ u)
    (hu' : (g.neighbors s u).card = 3) (hw' : (g.neighbors s w).card = 3)
    (ha : u ∉ g.near w) :
    4 ≤ s.card ∧ ∃ Z : Finset V, 3*Z.card ≤ budget (s.card-4) ∧
      W.card ≤ (restrictVertices A W i).card + (restrictVertices A W u).card + Z.card := by
  have hiu := neighbors_swap hi (show u ∈ g.neighbors s i by rw [he];simp)
  have hz : ∃ z, z ≠ i ∧ z ≠ u ∧ g.neighbors s u = {i,u,z} := by
    obtain ⟨p,q,hp,hq,hpq,hT⟩ := pair_of_three hu hu'
    rw [hT] at hiu
    simp only [mem_insert,mem_singleton] at hiu
    rcases hiu with h₀|rfl|rfl
    · contradiction
    · exact ⟨q,hpq.symm,hq.symm,by rw [hT];ext;simp;tauto⟩
    exact ⟨p,hpq,hp.symm,by rw [hT];ext;simp;tauto⟩
  obtain ⟨z,_,_,hz⟩ := hz
  have hz' : z ∈ g.neighbors s u := by rw [hz];simp
  have h₀ : u ∈ s \ g.near w := mem_sdiff.mpr ⟨hu,ha⟩
  have h₁ := card_pos.mpr (show (s \ g.near w).Nonempty from ⟨u,h₀⟩)
  rw [drop_card,hw'] at h₁
  let Z := restrictVertices A (restrictVertices A W w) z
  refine ⟨by omega,Z,?_,?_⟩
  · have hsub : (s \ g.near w) \ g.near z ⊂ s \ g.near w := by
      refine ssubset_iff_of_subset sdiff_subset |>.mpr ⟨u,h₀,?_⟩
      exact fun he' => (mem_sdiff.mp he').2 (g.symm (mem_inter.mp hz').1)
    have hl := card_lt_card hsub
    rw [drop_card g s w,hw'] at hl
    exact (ih _ _ (by omega : ((s \ g.near w) \ g.near z).card < s.card)
      ((h.cut w).cut z)).trans (budget_mono (by omega))
  · apply cover_three
    intro x hx
    by_cases hh : i ∈ A x
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,hh⟩))
    by_cases hk : u ∈ A x
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,hk⟩))
    have hmem (k) (hks : k ∈ s) (l : I) (hl : g.neighbors s k = {i,u,l}) :
        l ∈ A x := by
      obtain ⟨j,hj,hxj⟩ := h.maximal x hx k hks
      rw [hl] at hj
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl|rfl <;> first | contradiction | exact hxj
    exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hx,hmem i hi w he⟩,
      hmem u hu z hz⟩)

end RankCompetition.NR01.Transfer.Conflicts
