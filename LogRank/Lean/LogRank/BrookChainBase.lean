module

public import LogRank.SquareSlotBlock
public import LogRank.SquareSlotLink

/-! Ordered coefficients with one distinguished input. The remaining tape stores
ordinary powers of the same argument, with the inner branch in the first block. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix Jet Compression
open scoped Classical
variable {I J L T : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype T]
    {m n h : ℕ}

abbrev BranchMap (I : Type) (n : ℕ) := Matrix I (I × Tape I n) ℝ

/-- Place an ordinary operator on the second input. -/
def putRight (M : Matrix I (I × J) ℝ) (C : Matrix J L ℝ) : Matrix I (I × L) ℝ :=
  M * kronecker (1 : Matrix I I ℝ) C

/-- Feed the output of the inner branch into the distinguished input of the outer one. -/
def graft (e : J × L ≃ T) (A : Matrix I (I × J) ℝ)
    (B : Matrix I (I × L) ℝ) : Matrix I (I × T) ℝ :=
  (B * kronecker A (1 : Matrix L L ℝ)).submatrix id
    (((Equiv.prodAssoc I J L).trans ((Equiv.refl I).prodCongr e)).symm)

def joinTape (I : Type) {m n h : ℕ} (e : m+n = h) :
    Tape I m × Tape I n ≃ Tape I h :=
  blend (finSumFinEquiv.trans (finCongr e))

def chain (M : Matrix I (I × I) ℝ) : (n : ℕ) → BranchMap I n
  | 0 => Matrix.of fun o z => if o = z.1 then 1 else 0
  | n+1 => putRight M ((chain M n).submatrix id (prependSlot I n).symm)

def assemble (M : Matrix I (I × I) ℝ) (n : ℕ)
    (A : (j : Fin (n+1)) → BranchMap I j.val) : BranchMap I (n+1) :=
  -(∑ j : Fin (n+1), ((n-j.val+1).factorial : ℝ)⁻¹ •
    graft (joinTape I (show j.val + (n-j.val+1) = n+1 by omega))
      (A j) (chain M (n-j.val+1)))

/-- Ordinary homogeneous coefficients of the inverse of the filtered differential. -/
def invChain (M : Matrix I (I × I) ℝ) (w : I → ℝ) : (n : ℕ) → BranchMap I n
  | 0 => chain M 0
  | n+1 => diagonal w * assemble M n (fun j => invChain M w j.val)
termination_by n => n
decreasing_by exact j.isLt

/-- Positive degree part with the outer diagonal omitted. -/
def rawInv (M : Matrix I (I × I) ℝ) (w : I → ℝ) (n : ℕ) : BranchMap I (n+1) :=
  assemble M n (fun j => invChain M w j.val)

theorem invChain_zero (M : Matrix I (I × I) ℝ) (w : I → ℝ) :
    invChain M w 0 = chain M 0 := by rw [invChain]

theorem invChain_succ (M : Matrix I (I × I) ℝ) (w : I → ℝ) (n : ℕ) :
    invChain M w (n+1) = diagonal w * rawInv M w n := by
  rw [invChain, rawInv]

def response {R : Type} [CommRing R] [Algebra ℝ R] (A : BranchMap I n)
    (x y : I → R) (o : I) : R :=
  ∑ i, ∑ t : Tape I n, A o (i,t) • (y i * ∏ j, x (t j))

end LogRank.Square.Fast.Brook
