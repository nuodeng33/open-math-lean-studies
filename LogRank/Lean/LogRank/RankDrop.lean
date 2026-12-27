module

public import LogRank.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-! Restricting a matrix to a rectangle controls at least one of
the two full strips through it. The selected inputs need not be
distinct, and empty blocks are allowed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank

open Module
variable {X Y U V : Type}

/-- The rank loss of restricting to rows r counts exactly those
directions in the column span killed by this restriction. -/
theorem rank_restrict_rows {K : Type} [Field K] [Finite X]
    (A : Matrix X Y K) (r : U → X) :
    (A.submatrix r id).rank +
      finrank K ↥(Submodule.span K (Set.range A.col) ⊓
        (LinearMap.funLeft K K r).ker) = A.rank := by
  let _ := Fintype.ofFinite X
  let S := Submodule.span K (Set.range A.col)
  let L := LinearMap.funLeft K K r
  have he := (L.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,← S.finrank_map_subtype_eq,
    Submodule.map_comap_subtype] at he
  have hm : S.map L = Submodule.span K (Set.range (A.submatrix r id).col) := by
    unfold S
    rw [Submodule.map_span,← Set.range_comp]
    rfl
  rw [hm,Matrix.finrank_span_range_col] at he
  exact he

/-- The two strips through a block cost at most the full rank plus
the block rank. No restriction on the column index types is needed. -/
theorem rank_cross {K : Type} [Field K] [Finite X]
    (A : Matrix X Y K) (r : U → X) (c : V → Y) :
    (A.submatrix r id).rank + (A.submatrix id c).rank ≤
      A.rank + (A.submatrix r c).rank := by
  let _ := Fintype.ofFinite X
  let L := LinearMap.funLeft K K r
  have hs : Submodule.span K (Set.range (A.submatrix id c).col) ≤
      Submodule.span K (Set.range A.col) :=
    Submodule.span_mono (Set.range_comp_subset_range c A.col)
  have hi := Submodule.finrank_mono (inf_le_inf_left (α := Submodule K (X → K)) L.ker hs)
  rw [inf_comm L.ker,inf_comm L.ker] at hi
  have h₁ := rank_restrict_rows A r
  have h₂ := rank_restrict_rows (A.submatrix id c) r
  rw [show (A.submatrix id c).submatrix r id = A.submatrix r c from rfl] at h₂
  unfold L at hi
  omega

theorem rank_cross_half {K : Type} [Field K] [Finite X]
    (A : Matrix X Y K) (r : U → X) (c : V → Y) {s : ℕ}
    (h : (A.submatrix r c).rank ≤ s) :
    (A.submatrix r id).rank ≤ (A.rank+s)/2 ∨
      (A.submatrix id c).rank ≤ (A.rank+s)/2 := by
  have := rank_cross A r c
  omega

theorem rank_constant {K : Type} [Field K] [Finite X]
    (A : Matrix X Y K) {b : K} (h : ∀ x y, A x y = b) : A.rank ≤ 1 := by
  have hs : Submodule.span K (Set.range A.col) ≤
      Submodule.span K ({fun _ : X => b} : Set (X → K)) := by
    apply Submodule.span_mono
    rintro _ ⟨y,rfl⟩
    exact funext fun x => h x y
  have ht := (Submodule.finrank_mono hs).trans
    (finrank_span_le_card (R := K) ({fun _ : X => b} : Set (X → K)))
  rw [Matrix.finrank_span_range_col] at ht
  simpa using ht

variable [Finite X] [Finite U] {f : X → Y → Bool} {b : Bool}

omit [Finite X] in
/-- The block rank is bounded by the bit value, with no cost
for a zero block. -/
theorem bit_block_rank (r : U → X) (c : V → Y) (h : ∀ i j, f (r i) (c j) = b) :
    ((bitMatrix f).submatrix r c).rank ≤ b.toNat := by
  cases b with
  | false =>
    have he : (bitMatrix f).submatrix r c = 0 := by
      ext i j
      simp [h]
    rw [he,Matrix.rank_zero]
    exact Nat.zero_le _
  | true =>
    exact rank_constant _ (b := 1) fun i j => by simp [h]

theorem bit_rank_cross (r : U → X) (c : V → Y) (h : ∀ i j, f (r i) (c j) = b) :
    (bitMatrix (fun i y => f (r i) y)).rank + (bitMatrix (fun x j => f x (c j))).rank ≤
      (bitMatrix f).rank + b.toNat :=
  (rank_cross (bitMatrix f) r c).trans (Nat.add_le_add_left (bit_block_rank r c h) _)

theorem bit_rank_drop (r : U → X) (c : V → Y) (h : ∀ i j, f (r i) (c j) = b) :
    (bitMatrix (fun i y => f (r i) y)).rank ≤ ((bitMatrix f).rank+1)/2 ∨
      (bitMatrix (fun x j => f x (c j))).rank ≤ ((bitMatrix f).rank+1)/2 := by
  have hh := bit_rank_cross r c h
  have hb : b.toNat ≤ 1 := by cases b <;> decide
  omega

theorem bit_zero_rank_drop (r : U → X) (c : V → Y) (h : ∀ i j, f (r i) (c j) = false) :
    (bitMatrix (fun i y => f (r i) y)).rank ≤ (bitMatrix f).rank/2 ∨
      (bitMatrix (fun x j => f x (c j))).rank ≤ (bitMatrix f).rank/2 := by
  have hh := bit_rank_cross r c h
  rw [Bool.toNat_false,Nat.add_zero] at hh
  omega

end LogRank
