module

public import RankCompetition.NR01.OddStar

/-!
# Local graph counts for simple orthant slices

At most 37 vertices are reached in two steps in dimension six.
Two unmarked vertices therefore cannot spoil every two-step neighborhood
when there are at least 75 vertices.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}
  {x y z : Points W b}

theorem Linked.erase (h : Linked x y) :
    ∃ i ∈ active x.val, i ∉ active y.val ∧ (active x.val).erase i ⊆ active y.val := by
  obtain ⟨i,hi,hne,hkeep⟩ := h
  exact ⟨i,hi,hne,fun _ hj => hkeep _ (mem_erase.mp hj).2 (mem_erase.mp hj).1⟩

theorem Linked.ne (h : Linked x y) : x ≠ y := by
  obtain ⟨i,hi,hne,_⟩ := h
  exact fun e => hne (e ▸ hi)

theorem Linked.inter_card (h : Linked x y) :
    (active x.val ∩ active y.val).card + 1 = (active x.val).card := by
  obtain ⟨i,hi,hne,hs⟩ := h.erase
  have he : active x.val ∩ active y.val = (active x.val).erase i := by
    refine Subset.antisymm ?_ (subset_inter (erase_subset _ _) hs)
    intro j hj
    obtain ⟨hjx,hjy⟩ := mem_inter.mp hj
    exact mem_erase.mpr ⟨fun e => hne (e ▸ hjy),hjx⟩
  rw [he]
  exact card_erase_add_one hi

theorem Linked.reverse (h : Linked x y)
    (he : (active x.val).card = (active y.val).card) : Linked y x := by
  have hn : ∃ i ∈ active y.val, i ∉ active x.val := by
    by_contra! hh
    exact h.ne (Subtype.ext (y.property.unique x.property.1.1 fun j => hh j)).symm
  obtain ⟨i,hi,hne⟩ := hn
  have heq : active x.val ∩ active y.val = (active y.val).erase i := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨hjx,hjy⟩ := mem_inter.mp hj
      exact mem_erase.mpr ⟨fun e => hne (e ▸ hjx),hjy⟩
    · have := h.inter_card
      have := card_erase_add_one hi
      omega
  refine ⟨i,hi,hne,?_⟩
  intro j hj hji
  exact (mem_inter.mp (heq.symm ▸ (mem_erase.mpr ⟨hji,hj⟩ :
    j ∈ (active y.val).erase i) : j ∈ active x.val ∩ active y.val)).1

def neighbors (x : Points W b) : Finset (Points W b) :=
  univ.filter (Linked x)

@[simp] theorem mem_neighbors : y ∈ neighbors x ↔ Linked x y := by simp [neighbors]

theorem neighbors_card (simple : ∀ v : Points W b, BasisSet W (active v.val))
    (hW : NoRay W) (x : Points W b) : (neighbors x).card = finrank ℝ W := by
  obtain ⟨D,hd⟩ := directions_of_basis simple
  have hnext (i : active x.val) : ∃ y : Points W b, (i.val ∉ active y.val) ∧
      ∀ j ∈ active x.val, j ≠ i.val → j ∈ active y.val := by
    obtain ⟨v,_,_,_,he,hk,_⟩ := hd.pivot hW x i.property
    exact ⟨v,he,hk⟩
  choose next hne hk using hnext
  have hinj : Function.Injective next := by
    intro i j e
    apply Subtype.ext
    by_contra ne
    have h := hk j i i.property ne
    rw [← e] at h
    exact hne i h
  have he : neighbors x = univ.image next := by
    ext y
    rw [mem_neighbors,mem_image]
    constructor
    · rintro ⟨i,hi,hn,h⟩
      exact ⟨⟨i,hi⟩,mem_univ _,same_ray hi (hne ⟨i,hi⟩) hn (hk ⟨i,hi⟩) h⟩
    · rintro ⟨i,_,rfl⟩
      exact ⟨i,i.property,hne i,hk i⟩
  rw [he,card_image_of_injective _ hinj,card_univ,Fintype.card_coe,(simple x).card]

def ball (x : Points W b) : Finset (Points W b) :=
  insert x (neighbors x) ∪ ((neighbors x).biUnion fun y => (neighbors y).erase x)

theorem Linked.mem_ball (h : Linked x y) : y ∈ ball x :=
  mem_union_left _ (mem_insert_of_mem (mem_neighbors.mpr h))

theorem Linked.two_step (h : Linked x y) (h' : Linked y z) : z ∈ ball x := by
  by_cases he : z = x
  · exact mem_union_left _ (mem_insert.mpr (Or.inl he))
  · exact mem_union_right _ (mem_biUnion.mpr
      ⟨y,mem_neighbors.mpr h,mem_erase.mpr ⟨he,mem_neighbors.mpr h'⟩⟩)

theorem Rich.ball_card (hs : Rich W b) (hW : NoRay W) (x : Points W b) :
    (ball x).card ≤ finrank ℝ W + 1 + finrank ℝ W * (finrank ℝ W - 1) := by
  have hcard (v : Points W b) : (neighbors v).card = finrank ℝ W :=
    neighbors_card hs.simple hW v
  have hsmall (y : Points W b) (hy : y ∈ neighbors x) : ((neighbors y).erase x).card ≤ finrank ℝ W - 1 := by
    have hx := (mem_neighbors.mp hy).reverse ((hs.card x).trans (hs.card y).symm)
    have he := card_erase_add_one (mem_neighbors.mpr hx)
    rw [hcard] at he
    omega
  have hfirst := card_insert_le x (neighbors x)
  rw [hcard] at hfirst
  have hsecond : ((neighbors x).biUnion fun y => (neighbors y).erase x).card ≤
      ∑ _y ∈ neighbors x, (finrank ℝ W - 1) := card_biUnion_le.trans (sum_le_sum hsmall)
  rw [sum_const,hcard,smul_eq_mul] at hsecond
  exact (card_union_le _ _).trans (Nat.add_le_add hfirst hsecond)

theorem Rich.clean (hs : Rich W b) (hW : NoRay W)
    (marks : Finset (Points W b))
    (hm : (Fintype.card (Points W b) - marks.card) *
      (finrank ℝ W + 1 + finrank ℝ W * (finrank ℝ W - 1)) < Fintype.card (Points W b)) :
    ∃ x : Points W b, ∀ y, y = x ∨ Linked x y →
      y ∈ marks ∧ ∀ z, Linked y z → z ∈ marks := by
  let dirt := marksᶜ.biUnion ball
  have hbad : dirt.card ≤ ∑ _v ∈ marksᶜ,
      (finrank ℝ W + 1 + finrank ℝ W * (finrank ℝ W - 1)) :=
    card_biUnion_le.trans (sum_le_sum fun v _ => hs.ball_card hW v)
  rw [sum_const,card_compl,smul_eq_mul] at hbad
  have hlt : dirt.card < Fintype.card (Points W b) := hbad.trans_lt hm
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card (s := dirt)
    (t := univ) (by rw [card_univ]; exact hlt)
  have avoid (v : Points W b) (hv : x ∈ ball v) : v ∈ marks := by
    by_contra hn
    exact hx (mem_biUnion.mpr ⟨v,mem_compl.mpr hn,hv⟩)
  have rev {u v : Points W b} (h : Linked u v) : Linked v u :=
    h.reverse ((hs.card u).trans (hs.card v).symm)
  refine ⟨x,?_⟩
  rintro y (rfl|h)
  · exact ⟨avoid _ (mem_union_left _ (mem_insert_self _ _)),
      fun _ hz => avoid _ (rev hz).mem_ball⟩
  · exact ⟨avoid _ (rev h).mem_ball,fun _ hz => avoid _ ((rev hz).two_step (rev h))⟩

end RankCompetition.NR01.Odd.Slice
