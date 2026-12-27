module

public import LogRank.SpaceCalculus

/-! One restriction can make every nonzero member of a prescribed
function space survive on an absolute fraction of the original rows.
No probability law on the space is used. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ProductGrowth

open Finset Matrix

variable {X : Type} [Fintype X]

theorem exposed_pull {A : Finset X} (E : Space X)
    {w : ↥A → ℝ} (hw : w ∈ pull (Subtype.val : ↥A → X) E) (hn : w ≠ 0)
    [DecidableEq X] :
    dim (pull (Subtype.val : ↥(A \ ambient (supp w)) → X) E) <
      dim (pull (Subtype.val : ↥A → X) E) := by
  let M := Matrix.of fun (x : X) i => ((Module.finBasis ℝ E) i).val x
  have hm : Submodule.span ℝ (Set.range M.col) = E := basis_span E
  have he (S : Finset X) : dim (pull (Subtype.val : ↥S → X) E) = scanRank M S := by
    let v := (Subtype.val : ↥S → X)
    have he' : pull v E = Submodule.span ℝ (Set.range (M.submatrix v id).col) := by
      apply (congrArg (pull v) hm.symm).trans
      rw [pull,Submodule.map_span,← Set.range_comp]
      rfl
    exact (congrArg dim he').trans (finrank_span_range_col _)
  rw [he,he]
  obtain ⟨z,hz,rfl⟩ := hw
  have hx : ∃ i : ↥A, z i.val ≠ 0 := by
    by_contra! hh
    exact hn (funext hh)
  obtain ⟨i,hi⟩ := hx
  apply Exposes.decrease
  refine ⟨z,hm.symm ▸ hz,⟨i.val,i.property,hi⟩,?_⟩
  intro x hx hx'
  exact mem_ambient.mpr ⟨⟨x,hx⟩,(mem_supp _ _).mpr hx',rfl⟩

def Thick (E : Space X) (A : Finset X) (D : ℕ) : Prop :=
  Fintype.card X ≤ A.card * D ∧
    ∀ w ∈ pull (Subtype.val : ↥A → X) E, w ≠ 0 →
      Fintype.card X ≤ (supp w).card * D

/-- Among restrictions at least as efficient as the whole domain,
take one with the fewest points. Removing any nonempty support cuts
the dimension by at least one. -/
theorem thick_set [Nonempty X] (E : Space X) (hE : 1 ≤ E) :
    ∃ A : Finset X, A.Nonempty ∧ Thick E A (dim E) := by
  classical
  let m (S : Finset X) := dim (pull (Subtype.val : ↥S → X) E)
  let F := univ.filter fun S : Finset X => S.Nonempty ∧ Fintype.card X * m S ≤ S.card * dim E
  have hu : univ ∈ F := by
    refine mem_filter.mpr ⟨mem_univ _,univ_nonempty,?_⟩
    rw [card_univ]
    exact Nat.mul_le_mul_left _ (dim_pull _ _)
  obtain ⟨A,hA,hmin⟩ := F.exists_min_image Finset.card ⟨_,hu⟩
  obtain ⟨ha,hh⟩ := (mem_filter.mp hA).2
  have : Nonempty ↥A := ha.to_subtype
  have hp : 0 < m A := dim_pos ((pull_one _).ge.trans (pull_le hE))
  have hb := (Nat.le_mul_of_pos_right _ hp).trans hh
  refine ⟨A,ha,hb,fun w hw hn => ?_⟩
  let B := A \ ambient (supp w)
  have hsub : ambient (supp w) ⊆ A := by
    intro x hx
    obtain ⟨v,_,rfl⟩ := mem_ambient.mp hx
    exact v.property
  have hc : B.card = A.card - (supp w).card := by
    unfold B
    rw [card_sdiff_of_subset hsub,stable_ambient_card]
  have hd : m B < m A := exposed_pull E hw hn
  have hlt : B.card < A.card := by
    have hz : (supp w).Nonempty := by
      by_contra h0
      exact hn (funext fun i => by_contra fun hi => h0 ⟨i,(mem_supp w i).mpr hi⟩)
    rw [hc]
    exact Nat.sub_lt (card_pos.mpr ha) (card_pos.mpr hz)
  have hx : B.card * dim E ≤ Fintype.card X * m B := by
    by_cases h : B.Nonempty
    · by_contra! hh'
      exact hlt.not_ge (hmin B (mem_filter.mpr ⟨mem_univ _,h,hh'.le⟩))
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,zero_mul]
    exact Nat.zero_le _
  have hl := Nat.mul_le_mul_left (Fintype.card X) hd
  rw [Nat.mul_succ] at hl
  rw [hc,Nat.sub_mul] at hx
  omega

end LogRank.ProductGrowth
