module

public import LogRank.BrookEmitWord
public import LogRank.BrookEmitBalance
public import LogRank.BrookGrad

/-! Energy estimates for entire words of derivatives or creations. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V] {d k n m : ℕ}
    {T : Matrix I (V × J) ℝ} {δ : ℝ}

theorem raiseOne_le {X : I → FieldOf I} (hx : ∀ i, Within k (X i)) (hk : k+1 ≤ d) :
    sqMean d (raiseOne X) ≤ (d:ℝ)*vsq d X := by
  have h := sum_bias d X (fun i => part i (raiseOne X)) d
  have hq := within_raiseOne hx
  rw [← raiseOne_adjoint hx hq hk hk,bracket_self] at h
  have hg := grad_le (hq.mono hk) le_rfl
  have hd : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  apply le_of_mul_le_mul_left _ hd
  unfold vsq at h ⊢
  linarith only [h,hg]

theorem raiseMany_le {X : Tape I n → FieldOf I}
    (hx : ∀ x, Within k (X x)) (hk : k+n ≤ d) :
    sqMean d (raiseMany X) ≤ (d:ℝ)^n*vsq d X := by
  induction n with
  | zero => rw [raiseMany_zero,pow_zero,one_mul,vsq,Fintype.sum_unique]
  | succ n ih =>
    rw [raiseMany_succ,pow_succ',mul_assoc,vsq_cons]
    refine (raiseOne_le (fun i => within_raiseMany
      (fun x => hx (Match.cons i x))) hk).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [vsq,Finset.mul_sum]
    exact sum_le_sum fun i _ => ih (fun x => hx (Match.cons i x)) (by omega)

theorem wordPart_le {q : FieldOf I} (n : ℕ) (hq : Within k q) (hk : k ≤ d) :
    vsq d (fun x : Tape I n => wordPart x q) ≤ (k:ℝ)^n * sqMean d q := by
  induction n generalizing q with
  | zero => rw [pow_zero,one_mul,vsq,Fintype.sum_unique,wordPart_zero]
  | succ n ih =>
    rw [vsq_cons,pow_succ,mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (grad_le hq hk) (by positivity))
    rw [Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    simp only [wordPart_cons]
    exact ih ((hq.part i).mono (Nat.sub_le _ _))

theorem vsq_grad_le {X : J → FieldOf I} (hx : ∀ j, Within k (X j)) (hk : k ≤ d) :
    (∑ i, vsq d (fun j => part i (X j))) ≤ (d:ℝ)*vsq d X := by
  simp only [vsq]
  rw [sum_comm,Finset.mul_sum]
  exact sum_le_sum fun j _ => grad_le ((hx j).mono hk) le_rfl

end LogRank.Square.Fast.Brook
