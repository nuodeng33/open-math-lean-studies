module

public import LogRank.ArcSwapTally

/-! Composing the marks with bounded maps multiplies the squared cost once
per slot, even when the two marked index sets are different. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc.Swap

open Equiv Finset Real Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z U V : Type} [Fintype Z] [Fintype U] [Fintype V] {d k h n m s : ℕ}
    {H G J : Op Z d} {f : Coef Z d} {r t u a b C X : ℝ}

variable {M M' : Rect Z d U} {Q Q' : Rect Z d V}

def Moves (M M' : Rect Z d U) (a : ℝ) : Prop :=
  ∃ R : Matrix U U ℝ, Cost R a ∧ M = M' * Rᵀ

private theorem rectangular (M : Rect Z d U) (R : Matrix U U ℝ)
    (f : Coef Z d) (n : ℕ) :
    read (M*R) f n = factor Rᵀ n *ᵥ read M f n := by
  induction n generalizing f with
  | zero =>
    funext y
    simp [read_nil,mulVec,dotProduct,factor]
  | succ n ih =>
    funext y
    obtain ⟨⟨i,x⟩,rfl⟩ := (prependSlot _ _).surjective y
    change read _ _ _ (Match.cons i x) = (factor Rᵀ (n+1) *ᵥ read M f (n+1)) (Match.cons i x)
    rw [read_step,factor_apply]
    simp only [ih,Matrix.mul_apply,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [show (fun t => read M f (n+1) (Match.cons j t)) =
        fun t => ∑ a, M a j * read M (slice f a) n t from funext (read_step M f j)]
    simp only [mulVec,dotProduct,mul_sum,transpose_apply]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private theorem powers {R : Matrix U U ℝ} (ha : 0 ≤ a) (h : Cost R a) (n : ℕ) :
    Cost (factor R n) (a^n) := by
  induction n with
  | zero =>
    rw [factor_nil,pow_zero]
    exact cost_base
  | succ n ih =>
    rw [factor_succ,pow_succ']
    exact h.link ih ha _

theorem read_moves (ha : 0 ≤ a) (he : Moves M M' a) (f : Coef Z d) (n : ℕ) :
    en (read M f n) ≤ a^n * en (read M' f n) := by
  obtain ⟨R,hR,rfl⟩ := he
  rw [rectangular,transpose_transpose]
  exact powers ha hR n _

theorem tally_apply (M : Rect Z d U) (Q : Rect Z d V) (f : Coef Z d) (n m : ℕ) :
    tally M Q f n m = ∑ y : Tape V m, en (read M (cuts Q f m y) n) := by
  rw [tally,sum_comm]
  simp only [en_sum,read,dot_cuts,tail]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  rw [mix_comm]

theorem tally_mirror (M : Rect Z d U) (Q : Rect Z d V) (f : Coef Z d) (n m : ℕ) :
    tally M Q f n m = tally Q M f m n := by
  rw [tally,tally,sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  rw [tail,tail,mix_comm]

theorem tally_left_moves (ha : 0 ≤ a) (he : Moves M M' a) (Q : Rect Z d V)
    (f : Coef Z d) (n m : ℕ) :
    tally M Q f n m ≤ a^n * tally M' Q f n m := by
  rw [tally_apply,tally_apply,mul_sum]
  exact sum_le_sum fun _ _ => read_moves ha he _ _

theorem tally_moves (ha : 0 ≤ a) (he : Moves M M' a) (hg : Moves Q Q' a)
    (f : Coef Z d) (n m : ℕ) :
    tally M Q f n m ≤ a^(n+m) * tally M' Q' f n m := by
  apply (tally_left_moves ha he Q f n m).trans
  rw [pow_add,mul_assoc,tally_mirror,tally_mirror M' Q']
  exact mul_le_mul_of_nonneg_left (tally_left_moves ha hg M' f m n) (pow_nonneg ha _)

theorem four_moves (ha : 0 ≤ a) (he : Moves M M' a) (hg : Moves Q Q' a)
    (r : ℝ) (H : Op Z d) (f : Coef Z d) (s n m : ℕ) :
    four d (array r H M Q f s n m) ≤
      (a^(n+m))^2 * four d (array r H M' Q' f s n m) := by
  rw [four_sum,four_sum,mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [mul_left_comm ((a^(n+m))^2),← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (prob_nn _)
  apply pow_le_pow_left₀ (ce_pos _) _ _
  rw [array_ce,array_ce,mul_add]
  exact add_le_add (tally_moves ha he hg _ n m) (tally_moves ha he hg _ n m)

end LogRank.Square.Fast.Arc.Swap
