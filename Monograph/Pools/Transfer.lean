module

public import Pools.Sparse

@[expose] public section
namespace MultiplicationBudget.Pools
open Packing Finset
open scoped BigOperators
noncomputable section

variable {J A Ω T S : Type} [Fintype Ω] [Fintype T] [Fintype S] [Nonempty S]
  [Fintype A] [Nonempty A] [DecidableEq A] {top : Bool} {w b c : ℝ} {n m : ℕ}
  {X : Ω → A → ℕ} {Y : S → ℕ} {Z : T → J → ℕ}

def overhead (w : ℝ) (m a : ℕ) := 1+w^2*(2*m)/(a:ℝ)

lemma overhead_ge (w : ℝ) (m a : ℕ) : 1 ≤ overhead w m a := by
  unfold overhead
  exact le_add_of_nonneg_right (by positivity)

lemma parent_moment (I : Type) [Fintype I] [DecidableEq I] (le : Fintype.card I ≤ m) :
    (𝔼 p : I × Bool → A, (w^2)^loss p) ≤
      overhead w m (Fintype.card A)^(2*Fintype.card I) := by
  apply (moment (sq_nonneg w)).trans
  rw [Fintype.card_prod,Fintype.card_bool,mul_comm (Fintype.card I)]
  apply pow_le_pow_left₀ (by positivity)
  unfold overhead
  push_cast
  exact add_le_add_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by gcongr) (by positivity)) (by positivity)) _

omit [DecidableEq A] in
theorem Sparse.next (old : Sparse n w c Y X) (next : Layer top b X Z)
    (cw : 1 ≤ c) (ww : 1 ≤ w) (bp : 0 ≤ b) (arity : 2*m ≤ n) :
    Sparse m w (b*c^2*overhead w m (Fintype.card A)^2) (doubled Y) Z := by
  classical
  intro I _ _ le e inj φ B test
  have nn := test.positive
  have each (p : I × Bool → A) :
      guarded top p (𝔼 x, φ (together p (X x))) ≤
        c^(2*Fintype.card I)*(B*(w^2)^loss p) :=
    (guarded_le _ (Finset.expect_nonneg (fun _ _ => test.nonneg _))).trans
      (old.collisions cw ww (by omega) test p)
  apply (next I e inj φ test.nonneg).trans
  apply (mul_le_mul_of_nonneg_left (avg_mono each) (by positivity)).trans
  rw [←Finset.mul_expect,←Finset.mul_expect]
  have h := parent_moment (A := A) (w := w) I le
  have cp : 0 ≤ c := zero_le_one.trans cw
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h nn) (by positivity))
    (by positivity)).trans_eq
  simp only [mul_pow,pow_mul]
  ring

end
end MultiplicationBudget.Pools
