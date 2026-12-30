module

public import LogRank.BrookFireAdjoint
public import LogRank.BrookFireTensor
public import LogRank.BrookGradOperator

/-! Exact extraction of the linear part and the remaining ordered branches. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
namespace Fire

variable {I : Type} [Fintype I] {d h n : ℕ}

variable {M : Matrix I (I × I) ℝ} {H : I → FieldOf I}

def term (M : Matrix I (I × I) ℝ) (w τ v c : I → ℝ) (H : I → FieldOf I) (n : ℕ) :=
  contractWord (branch (rawInv M w n) τ (fun i => w i * v i) c) H

theorem term_eq (M : Matrix I (I × I) ℝ) (w τ v c : I → ℝ)
    (hh : ∀ i, Within d (H i)) (n : ℕ) :
    term M w τ v c H n = raiseOne (fun o => (v o:ℂ) •
      treat (invChain M w (n+1)) τ (fun i => (c i:ℂ) • H i) o) := by
  rw [term,contractWord,invChain_succ]
  apply congrArg raiseOne
  funext o
  simp only [applyWord,treat,branch_apply,Matrix.diagonal_mul,Finset.smul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
  rw [(ConstantOp.word x).scale (hh i)]
  simp only [Complex.ofReal_mul,smul_smul]
  congr 1
  ring

theorem treat_zero (M : Matrix I (I × I) ℝ) (w τ : I → ℝ) (H : I → FieldOf I) (o : I) :
    treat (invChain M w 0) τ H o = H o := by
  simp [treat,invChain_zero,chain,wordPart_zero,ite_smul]

theorem fire_eq (M : Matrix I (I × I) ℝ) (d : ℕ) (w τ v c : I → ℝ)
    {k : ℕ} (hh : ∀ i, Within k (H i)) :
    fire M d w τ v (fun i => (c i:ℂ) • H i) =
      raiseOne (fun i => (v i:ℂ) • ((c i:ℂ) • H i)) +
      ∑ n ∈ range d, term M w τ v c H n := by
  have he (o : I) : shift M d w τ (fun i => (c i:ℂ) • H i) o =
      (c o:ℂ) • H o + ∑ n ∈ range d,
        treat (invChain M w (n+1)) τ (fun i => (c i:ℂ) • H i) o := by
    rw [shift,sum_range_succ',treat_zero,add_comm]
  simp only [fire,he,smul_add,mul_add,sum_add_distrib,Finset.smul_sum,
    Finset.mul_sum,term_eq M w τ v c hh,raiseOne]
  exact congrArg (_ + ·) sum_comm

end Fire
end LogRank.Square.Fast.Brook
