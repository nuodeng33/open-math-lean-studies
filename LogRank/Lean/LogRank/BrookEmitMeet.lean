module

public import LogRank.BrookEmitEnergy

/-! The commutator is one power of the ambient degree cheaper than full creation. -/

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

theorem meetLetter_single (X : Tape I 1 → FieldOf I) (i : I) :
    meetLetter i X = X (Match.cons i default) := by
  simp only [meetLetter,raiseMany_zero,raiseOne,mul_zero,sum_const_zero,add_zero]

private theorem meet_bound (n : ℕ) (D X : ℝ) (hd : 0 ≤ D) (hx : 0 ≤ X) :
    2*(D^(n+1)*X + D*(4^n*D^n*X)) ≤ 4^(n+1)*D^(n+1)*X := by
  have h : (1:ℝ) ≤ 4^n := one_le_pow₀ (by norm_num)
  rw [pow_succ,pow_succ]
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ D^n*D*X by positivity)]

theorem meetLetter_le {X : Tape I (n+1) → FieldOf I}
    (hx : ∀ x, Within k (X x)) (hk : k+(n+1) ≤ d) :
    vsq d (fun i => meetLetter i X) ≤ 4^n*(d:ℝ)^n * vsq d X := by
  induction n with
  | zero =>
    rw [vsq_cons]
    simp only [vsq,meetLetter_single,Fintype.sum_unique,pow_zero,one_mul]
    exact le_rfl
  | succ n ih =>
    let Y (i : I) (x : Tape I (n+1)) := X (Match.cons i x)
    have hy (i : I) (x : Tape I (n+1)) := hx (Match.cons i x)
    have he (i : I) :
        sqMean d (meetLetter i X) ≤
          2*((d:ℝ)^(n+1)*vsq d (Y i) + (d:ℝ)*vsq d (fun j => meetLetter i (Y j))) := by
      rw [meetLetter]
      refine (sqMean_add_twice d _ _).trans (mul_le_mul_of_nonneg_left
        (add_le_add (raiseMany_le (hy i) (by omega)) ?_) (by norm_num))
      exact raiseOne_le (fun j => within_meetLetter i (hy j)) hk
    refine (sum_le_sum (s := univ) (fun i _ => he i)).trans ?_
    refine le_trans ?_ (meet_bound n d (vsq d X) (by positivity) (vsq_nn _))
    rw [← Finset.mul_sum,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,vsq_cons]
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by norm_num)
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [Finset.mul_sum]
    simp only [vsq]
    rw [sum_comm]
    exact sum_le_sum fun j _ => ih (hy j) (by omega)

end LogRank.Square.Fast.Brook
