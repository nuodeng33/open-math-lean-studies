module

public import LogRank.RetainedCells
public import LogRank.JetDampEval

/-! Damping on a word of length j pays for its own factorial.
This does not require the factorial of the full degree to fit the base. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rounds

open Finset Matrix Jet Compression
variable {X Y Z V : Type} {k : ℕ} {a : ℝ}
set_option exponentiation.threshold 10000

theorem long_word_cost (hf : (k:ℝ) ≤ a^2) (w : Key Z k) :
    costWord w ≤ (a^w.val.length)^2 := by
  have hw : (w.val.length:ℝ) ≤ a^2 :=
    (show (w.val.length:ℝ) ≤ k by exact_mod_cast w.property).trans hf
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  exact (show costWord w ≤ (w.val.length:ℝ)^w.val.length by
    unfold costWord
    exact_mod_cast Nat.factorial_le_pow w.val.length).trans
      (pow_le_pow_left₀ (by positivity) hw _)

variable [Fintype Z]

def Fitted (g : X → Y → Bool) (z : X → Z → ℝ) (U : X → Finset Y)
    (b m k c : ℕ) : Prop :=
  Fintype.card Z ≤ b^c ∧ (∀ x, en (z x) ≤ (b:ℝ)^1150) ∧
    ∀ x, ∀ y ∈ U x, Represents g z b m k x y

theorem pay_damp_cost (ha : 0 < a) (hf : (k:ℝ) ≤ a^2) (f : Key Z k → ℝ) :
    en (pay (damp Z k a *ᵥ f)) ≤ en f := by
  rw [en_sum,en_sum]
  apply sum_le_sum
  intro w _
  rw [pay,mul_pow,Real.sq_sqrt (cost_pos w).le,damp_apply,mul_pow,← mul_assoc]
  exact mul_le_of_le_one_left (sq_nonneg _) (by
    rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
    exact long_word_cost hf w)

theorem damp_exact_feature [Fintype V] (e : Z ≃ V) (ha : a ≠ 0) (z : X → Z → ℝ)
    (x i : X) (f : Key Z k → ℝ) :
    (Angle.features (relabel e (a • z)) 1 x (k+1) *ᵥ
      place (codeWord e k) (pay (damp Z k a *ᵥ f))) i =
      Jet.eval (z i-z x) ⬝ᵥ f := by
  rw [exact_feature,Pi.smul_apply,Pi.smul_apply,← smul_sub,
    dotProduct_mulVec,← mulVec_transpose,damp_symm,damp_eval ha]

end LogRank.Rounds
