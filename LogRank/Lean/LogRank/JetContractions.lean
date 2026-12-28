module

public import LogRank.JetMerge

/-! A coefficient criterion for associativity of products on an ordered dictionary. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

variable {I : Type} [Fintype I]

theorem left_expand (M : Matrix I (I × I) ℝ) (a b c : I → ℝ) (w : I) :
    (M *ᵥ tens (M *ᵥ tens a b) c) w =
    ∑ x, ∑ y, ∑ z, (∑ i, M w (i,z) * M i (x,y)) * (a x * b y * c z) := by
  simp only [mulVec,dotProduct,Fintype.sum_prod_type,tens,Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm]
  have hh (z : I) :
      (∑ i, ∑ x, ∑ y, M w (i,z) * (M i (x,y) * (a x * b y) * c z)) =
      ∑ x, ∑ y, ∑ i, M w (i,z) * M i (x,y) * (a x * b y * c z) := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [hh]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem right_expand (M : Matrix I (I × I) ℝ) (a b c : I → ℝ) (w : I) :
    (M *ᵥ tens a (M *ᵥ tens b c)) w =
    ∑ x, ∑ y, ∑ z, (∑ i, M w (x,i) * M i (y,z)) * (a x * b y * c z) := by
  simp only [mulVec,dotProduct,Fintype.sum_prod_type,tens,Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem associative (M : Matrix I (I × I) ℝ)
    (h : ∀ x y z w, (∑ i, M w (i,z) * M i (x,y)) = ∑ i, M w (x,i) * M i (y,z))
    (a b c : I → ℝ) :
    M *ᵥ tens (M *ᵥ tens a b) c = M *ᵥ tens a (M *ᵥ tens b c) := by
  ext w
  rw [left_expand,right_expand]
  simp only [h]

end LogRank.Jet
