module

public import LogRank.BrookGrad
public import LogRank.BrookEmitDiff

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {I J : Type} [Fintype I] {d k m n : ℕ} {F G : FieldOf I}

theorem wordPart_mul_falling (n : ℕ) (hf : Within k F) (hg : Within m G) (hk : k+m ≤ d) :
    vsq d (fun x : Tape I n => wordPart x F * G) ≤
      (k.descFactorial n:ℝ) * sqMean d (F*G) := by
  induction n generalizing k F with
  | zero => rw [vsq,Fintype.sum_unique,wordPart_zero,Nat.descFactorial_zero,Nat.cast_one,one_mul]
  | succ n ih =>
    have hs : k.descFactorial (n+1) = (k-1).descFactorial n * k := by
      cases k with
      | zero => rw [Nat.zero_descFactorial_succ,Nat.mul_zero]
      | succ k => rw [Nat.succ_descFactorial_succ,Nat.succ_sub_one,Nat.mul_comm]
    rw [vsq,Match.sum_cons,hs,Nat.cast_mul,mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (grad_mul_le hf hg hk) (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    simp only [wordPart_cons]
    exact ih (hf.part i) (by omega)

theorem wordPart_mul_le (n : ℕ) (hf : Within k F) (hg : Within m G) (hk : k+m ≤ d) :
    vsq d (fun x : Tape I n => wordPart x F * G) ≤
      (k:ℝ)^n * sqMean d (F*G) := by
  apply (wordPart_mul_falling n hf hg hk).trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.descFactorial_le_pow k n)
    (sqMean_nn _)

theorem wordPart_pair_falling (p q : ℕ) (hf : Within k F) (hg : Within m G) (hk : k+m ≤ d) :
    vsq d (fun x : Tape I p × Tape I q => wordPart x.1 F * wordPart x.2 G) ≤
      ((k.descFactorial p:ℝ) * (m.descFactorial q:ℝ)) * sqMean d (F*G) := by
  rw [vsq,Fintype.sum_prod_type,mul_comm (k.descFactorial p:ℝ),mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (wordPart_mul_falling p hf hg hk)
    (by positivity))
  rw [vsq,mul_sum]
  refine sum_le_sum fun x _ => ?_
  have hs := wordPart_mul_falling q hg (within_wordPart hf x) (by omega : m+(k-p) ≤ d)
  simpa only [vsq,mul_comm (wordPart x F)] using hs

theorem wordPart_pair_le (p q : ℕ) (hf : Within k F) (hg : Within m G) (hk : k+m ≤ d) :
    vsq d (fun x : Tape I p × Tape I q => wordPart x.1 F * wordPart x.2 G) ≤
      ((k:ℝ)^p * (m:ℝ)^q) * sqMean d (F*G) := by
  apply (wordPart_pair_falling p q hf hg hk).trans
  apply mul_le_mul_of_nonneg_right _ (sqMean_nn _)
  exact mul_le_mul (by exact_mod_cast Nat.descFactorial_le_pow k p)
    (by exact_mod_cast Nat.descFactorial_le_pow m q) (by positivity) (by positivity)

end LogRank.Square.Fast.Brook
