module

public import LogRank.BrookChainStep

/-! Evaluate every coefficient of the inverse differential on a commutative algebra. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix Jet Compression
open scoped Classical
variable {I J L T : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype T]
    {m n h : ℕ}

variable {R : Type} [CommRing R] [Algebra ℝ R]
    (M : Matrix I (I × I) ℝ) (w : I → ℝ) (n : ℕ) (x y : I → R)

def responseLinear : BranchMap I n →ₗ[ℝ] (I → R) where
  toFun A := response A x y
  map_add' A B := by
    funext o
    simp only [response, Matrix.add_apply, Pi.add_apply, add_smul, sum_add_distrib]
  map_smul' c A := by
    funext o
    simp only [response, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
      mul_smul, smul_sum]

theorem response_chain_zero : response (chain M 0) x y = y := by
  funext o
  simp [response, chain, ite_smul]

theorem response_chain_succ :
    response (chain M (n+1)) x y = fuse M y (response (chain M n) x x) := by
  funext o
  rw [chain, response, fuse]
  refine sum_congr rfl fun i _ => ?_
  rw [← (prependSlot I n).sum_comp (fun t =>
    putRight M ((chain M n).submatrix id (prependSlot I n).symm) o (i,t) •
      (y i * ∏ j, x (t j))), Fintype.sum_prod_type]
  simp only [putRight_apply, submatrix_apply, Equiv.symm_apply_apply, id_eq,
    prependSlot_prod, sum_smul, mul_smul, response, mul_sum, mul_smul_comm, smul_sum]
  have h (F : I → Tape I n → I → R) :
      (∑ j, ∑ t, ∑ k, F j t k) = ∑ k, ∑ j, ∑ t, F j t k := by
    simp_rw [show ∀ j, (∑ t, ∑ k, F j t k) = ∑ k, ∑ t, F j t k from fun _ => sum_comm]
    exact sum_comm
  exact h _

theorem response_invChain_zero : response (invChain M w 0) x y = y := by
  rw [invChain_zero, response_chain_zero]

theorem response_rawInv :
    response (rawInv M w n) x y =
      -(∑ j : Fin (n+1), ((n-j.val+1).factorial : ℝ)⁻¹ •
        fuse M (response (invChain M w j.val) x y) (response (chain M (n-j.val)) x x)) := by
  change responseLinear (n+1) x y (rawInv M w n) = _
  rw [rawInv, assemble, map_neg, map_sum]
  apply congrArg Neg.neg
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul]
  exact congrArg (((n-j.val+1).factorial : ℝ)⁻¹ • ·)
    ((response_graft _ _ _ _ _).trans (response_chain_succ _ _ _ _))

theorem response_invChain_succ :
    response (invChain M w (n+1)) x y =
      fun o => w o • (response (rawInv M w n) x y o) := by
  funext o
  simp only [invChain_succ, response, Matrix.diagonal_mul, mul_smul, smul_sum]

end LogRank.Square.Fast.Brook
