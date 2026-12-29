import PairsTwo

noncomputable section
namespace RootBudget
open Polynomial
variable {K : Type} [Field K]
variable {n m : ℕ} {a b c : K[X]}

def recPair (K : Type) [Field K] : ℕ → K[X] × K[X]
  | 0 => (1,0)
  | n+1 =>
    let (u,v) := recPair K n
    (u+(1+X)*v,u+v)

abbrev top (K : Type) [Field K] (n : ℕ) := (recPair K n).1
abbrev bot (K : Type) [Field K] (n : ℕ) := (recPair K n).2

theorem topStep (K : Type) [Field K] (n : ℕ) :
    top K (n+1) = top K n + (1+X) * bot K n := by
  simp [top,bot,recPair]
theorem botStep (K : Type) [Field K] (n : ℕ) :
    bot K (n+1) = top K n + bot K n := by
  simp [top,bot,recPair]

theorem identityPair (K : Type) [Field K] (n : ℕ) :
    (top K n)^2 - (1+X)*(bot K n)^2 = (-X)^n := by
  induction n with
  | zero => simp [top,bot,recPair]
  | succ n ih =>
    rw [topStep,botStep,pow_succ (-X : K[X]) n,←ih]
    ring

theorem constantPair (K : Type) [Field K] (n : ℕ) :
    (top K (n+1)).eval 0 = 2^n ∧ (bot K (n+1)).eval 0 = 2^n := by
  induction n with
  | zero => simp [top,bot,recPair]
  | succ n ih =>
    rw [topStep,botStep K (n+1),eval_add,eval_mul,eval_add,eval_add,eval_one,eval_X,ih.1,ih.2]
    constructor <;> ring

theorem boundPair (K : Type) [Field K] (n : ℕ) :
    (top K (n+1)).natDegree ≤ (n+1)/2 ∧ (bot K (n+1)).natDegree ≤ n/2 := by
  induction n with
  | zero => simp [top,bot,recPair]
  | succ n ih =>
    rw [topStep,botStep K (n+1)]
    have e := natDegree_mul_le (p := (1+X:K[X])) (q := bot K (n+1))
    rw [polyDegree] at e
    constructor <;> apply (natDegree_add_le _ _).trans <;> omega

theorem actualRoot (K : Type) [Field K] [NeZero (2:K)] (n : ℕ) :
    SameRoot (n+1) (top K (n+1)) (bot K (n+1)) := by
  obtain ⟨ha,hb⟩ := constantPair K n
  refine ⟨ha.trans hb.symm, by rw [hb]; exact pow_ne_zero _ two_ne_zero,?_⟩
  unfold Contact
  rw [identityPair,neg_pow]
  exact dvd_mul_left _ _


end RootBudget
