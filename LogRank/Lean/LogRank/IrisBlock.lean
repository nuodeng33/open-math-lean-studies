module

public import LogRank.BrookSplitFuse

/-! Orthogonal sum of two letter products with all mixed structure constants zero. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Iris

open Finset Matrix Jet Compression Moment Square Square.Fast Brook
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
    {R : Type} [CommRing R] [Algebra ℝ R]
    {M : Matrix I (I × I) ℝ} {N : Matrix J (J × J) ℝ}

def block (M : Matrix I (I × I) ℝ) (N : Matrix J (J × J) ℝ) :
    Matrix (I ⊕ J) ((I ⊕ J) × (I ⊕ J)) ℝ :=
  Matrix.of fun i jk => match i, jk with
    | .inl i, (.inl j,.inl k) => M i (j,k)
    | .inr i, (.inr j,.inr k) => N i (j,k)
    | _, _ => 0

theorem block_law (hm : Law M) (hn : Law N) : Law (block M N) := by
  constructor
  · rintro (i|i) (j|j) (k|k) <;> simp only [block,of_apply]
    · exact hm.symm _ _ _
    exact hn.symm _ _ _
  rintro (o|o) (i|i) (j|j) (k|k) <;> simp [block,Fintype.sum_sum_type]
  · exact hm.triple _ _ _ _
  exact hn.triple _ _ _ _

theorem block_inl (M : Matrix I (I × I) ℝ) (N : Matrix J (J × J) ℝ)
    (x y : I ⊕ J → R) (i : I) :
    fuse (block M N) x y (.inl i) = fuse M (x ∘ Sum.inl) (y ∘ Sum.inl) i := by
  simp [fuse,block,Fintype.sum_sum_type]

theorem block_inr (M : Matrix I (I × I) ℝ) (N : Matrix J (J × J) ℝ)
    (x y : I ⊕ J → R) (i : J) :
    fuse (block M N) x y (.inr i) = fuse N (x ∘ Sum.inr) (y ∘ Sum.inr) i := by
  simp [fuse,block,Fintype.sum_sum_type]

theorem block_cost {b : ℝ} (hm : Cost M b) (hn : Cost N b) (hb : 0 ≤ b) :
    Cost (block M N) b := by
  intro x
  let y : I × I → ℝ := fun p => x (.inl p.1,.inl p.2)
  let z : J × J → ℝ := fun p => x (.inr p.1,.inr p.2)
  have he : en (block M N *ᵥ x) = en (M *ᵥ y) + en (N *ᵥ z) := by
    simp [en_sum,y,z,mulVec,dotProduct,Fintype.sum_prod_type,Fintype.sum_sum_type,block]
  have hu : en y + en z ≤ en x := by
    simp only [y,z,en_sum,Fintype.sum_prod_type,Fintype.sum_sum_type,Finset.sum_add_distrib]
    exact add_le_add (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_left (by positivity))
  rw [he]
  apply (add_le_add (hm y) (hn z)).trans
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left hu hb

end LogRank.Iris
