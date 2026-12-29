module

public import LogRank.SwapBasisProtocol

/-! Read the difference from the transpose of a single operator on two slots. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SwapBasis

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real BlockTilt BlockQuad BlockComm ColumnCost
variable {s t l ρ : ℝ}

variable [Fintype I] [Fintype J] {a : X → I → ℝ} {g : X → J → ℝ}
  {x : X} {D : J → Matrix I I ℝ}
variable {R : Matrix (I × J) (I × J) ℝ}

def acts (R : Matrix (I × J) (I × J) ℝ) (w : J → ℝ) (j : J) : Matrix I I ℝ :=
  Matrix.of fun b c => -∑ d, w d * R (b,d) (c,j)

theorem acts_dual (R : Matrix (I × J) (I × J) ℝ) (w : J → ℝ)
    (u : I → ℝ) (j : J) (c : I) :
    ((acts R w j)ᵀ *ᵥ u) c = -(Rᵀ *ᵥ tensor u w) (c,j) := by
  simp only [mulVec,dotProduct,Fintype.sum_prod_type,acts,transpose_apply,of_apply,tensor,
    neg_mul,sum_mul,← sum_neg_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem contract (R : Matrix (I × J) (I × J) ℝ) (w z : J → ℝ)
    (u v : I → ℝ) :
    z ⬝ᵥ (fun j => (acts R w j *ᵥ v) ⬝ᵥ u) =
      - (tensor u w ⬝ᵥ (R *ᵥ tensor v z)) := by
  have he (j : J) : (acts R w j *ᵥ v) ⬝ᵥ u =
      ∑ c, -(Rᵀ *ᵥ tensor u w) (c,j)*v c := by
    rw [dotProduct_comm,dotProduct_mulVec,← mulVec_transpose]
    exact sum_congr rfl fun _ _ => by rw [acts_dual]
  rw [dotProduct_mulVec,← mulVec_transpose]
  simp_rw [he]
  simp only [dotProduct,tensor,Fintype.sum_prod_type,mul_sum]
  rw [sum_comm]
  simp only [← sum_neg_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def Control (R : Matrix (I × J) (I × J) ℝ) (w : J → ℝ) (l : ℝ) : Prop :=
  ∀ u, (Rᵀ *ᵥ tensor u w) ⬝ᵥ (Rᵀ *ᵥ tensor u w) ≤ l * (u ⬝ᵥ u)

theorem Control.budget {w : J → ℝ} (hr : Control R w l) : Budget (acts R w) l := by
  intro u
  apply le_trans _ (hr u)
  simp only [dotProduct,Fintype.sum_prod_type,acts_dual,neg_mul_neg]
  rw [sum_comm]

end LogRank.SwapBasis
