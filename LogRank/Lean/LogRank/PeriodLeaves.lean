module

public import LogRank.PeriodKernel

/-! The row set of an active derivative rectangle can be chosen uniformly large for either color. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {X Y : Type} {n k p q t : ℕ}

open Module
variable {h c m L : ℕ} {f : X → Y → Bool} {A S T : Finset X} {B V : Finset Y}
variable {y z : Y} {b : Bool}

theorem large_leaf {I : Type} [Fintype I] (C : I → Finset X) (D : I → Set Y)
    (hc : ∀ x ∈ S, ∃ i, x ∈ C i ∧ y ∈ D i) (hs : 0 < S.card) :
    ∃ i, y ∈ D i ∧ S.card ≤ Fintype.card I * (C i).card := by
  let T := univ.filter fun i => y ∈ D i
  have ht : S ⊆ T.biUnion C := by
    intro x hx
    obtain ⟨i,hi,hy⟩ := hc x hx
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hy⟩,hi⟩
  have hn : T.Nonempty := by
    obtain ⟨x,hx⟩ := card_pos.mp hs
    obtain ⟨i,hi,_⟩ := mem_biUnion.mp (ht hx)
    exact ⟨i,hi⟩
  obtain ⟨i,hi,hm⟩ := T.exists_max_image (fun i => (C i).card) hn
  exact ⟨i,(mem_filter.mp hi).2,(card_le_card ht).trans
    ((card_biUnion_le_card_mul _ _ _ hm).trans (Nat.mul_le_mul_right _ (card_le_univ T)))⟩

theorem leaves (ha : A.Nonempty) (hn : ¬ Drop f A B L)
    (hL : 2 * size f A B * 2^c ≤ 2^L) {g : Y → Y}
    (hc : Covers (Translates.change g f) b (2^c)) :
    ∃ U : Fin (2^c) → Angle.Functions A,
      (∀ i, 16*finrank ℝ (U i) ≤ size f A B) ∧
      ∀ y ∈ B, g y ∈ B → A.card ≤ 2 * size f A B * (side f A y (g y) b).card →
        ∃ i, contrast f A y (g y) (!b) ∈ U i := by
  obtain ⟨C,D,he⟩ := hc
  let T i := A.filter (· ∈ C i)
  have ht (i) : T i ⊆ A := filter_subset _ _
  let U i := if A.card ≤ 2^L * (T i).card then silent f B (ht i) else ⊥
  refine ⟨U,?_,?_⟩
  · intro i
    unfold U
    by_cases h : A.card ≤ 2^L * (T i).card
    · rw [ite_eq_left h]
      exact (silent_short hn (ht _) h).le
    rw [ite_eq_right h,finrank_bot,mul_zero]
    exact Nat.zero_le _
  intro y hy hz hb
  have hs := ha.card_pos.trans_le hb
  have hv : 0 < (side f A y (g y) b).card := Nat.pos_of_mul_pos_left hs
  have hcov (x) (hx : x ∈ side f A y (g y) b) : ∃ i, x ∈ T i ∧ y ∈ D i := by
    obtain ⟨hx,hh⟩ := mem_filter.mp hx
    obtain ⟨i,hi,hj⟩ := (he x y).mp hh
    exact ⟨i,mem_filter.mpr ⟨hx,hi⟩,hj⟩
  obtain ⟨i,hi,hj⟩ := large_leaf T D hcov hv
  rw [Fintype.card_fin] at hj
  have hh : A.card ≤ 2^L * (T i).card := by
    apply (hb.trans (Nat.mul_le_mul_left _ hj)).trans
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ hL
  refine ⟨i,?_⟩
  rw [show U i = silent f B (ht i) from ite_eq_left hh]
  exact silent_contains _ hy hz (fun x hx => (he x y).mpr ⟨i,(mem_filter.mp hx).2,hi⟩)

end LogRank.Periods
