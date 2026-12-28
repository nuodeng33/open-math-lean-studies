module

public import LogRank.CrossNorm
public import LogRank.MatrixShrink

/-! Two local operators on different factors exchange the shared indices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Exchange

open Finset Matrix Moment Compression
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

/-- Blocks indexed by the coordinate on the shared factor. -/
def join (K : J → J → Matrix V V ℝ) : Matrix (J × V) (J × V) ℝ :=
  Matrix.of fun a b => K a.1 b.1 a.2 b.2

def atSlot (x : J × V → ℝ) (i : J) (a : V) := x (i,a)

theorem join_mul (K : J → J → Matrix V V ℝ) (x : J × V → ℝ) (i : J) :
    atSlot (join K *ᵥ x) i = ∑ j, K i j *ᵥ atSlot x j := by
  funext v
  simp only [atSlot,join,mulVec,dotProduct,of_apply,Fintype.sum_prod_type,Finset.sum_apply]

theorem middle (x y : J × V → ℝ) :
    x ⬝ᵥ y = ∑ i, atSlot x i ⬝ᵥ atSlot y i := Fintype.sum_prod_type _

omit [Fintype V] [Fintype J] in
theorem join_symm {K : J → J → Matrix V V ℝ} (hk : ∀ i j, (K i j)ᵀ = K j i) :
    (join K)ᵀ = join K := by
  ext a b
  exact congrArg (fun m : Matrix V V ℝ => m a.2 b.2) (hk b.1 a.1)

/-- Sum of the squared block images of a single vector. -/
def Slice (K : J → J → Matrix V V ℝ) (δ : ℝ) :=
  ∀ x, (∑ i, ∑ j, en (K i j *ᵥ x)) ≤ δ^2 * en x

theorem join_product {K L : J → J → Matrix V V ℝ}
    (hk : ∀ i j, (K i j)ᵀ = K j i) (hl : ∀ i j, (L i j)ᵀ = L j i)
    (hc : ∀ i j k l, K i j * L k l = L k l * K i j)
    (x y : J × V → ℝ) :
    (join K *ᵥ x) ⬝ᵥ (join L *ᵥ y) =
      ∑ i, ∑ j, ∑ l, (L l i *ᵥ atSlot x j) ⬝ᵥ (K j i *ᵥ atSlot y l) := by
  rw [middle]
  refine sum_congr rfl fun i _ => ?_
  rw [join_mul,join_mul,sum_dotProduct]
  refine sum_congr rfl fun j _ => ?_
  rw [dotProduct_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [adjoint (L i l),hl,mulVec_mulVec,← hc,← mulVec_mulVec,dotProduct_comm,adjoint (K i j),hk,
    dotProduct_comm]

end LogRank.Exchange
