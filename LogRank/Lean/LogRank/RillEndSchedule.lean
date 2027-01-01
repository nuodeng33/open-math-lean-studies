module

public import LogRank.RillEndBarrier
public import LogRank.RillRunSchedule

/-! Verify the budget lower bound on the actual ramp and tail. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RillRun

open Real
variable {n p W t j m l a : ℕ}

private theorem pay (hn : 8 ≤ n) (ha : Allowed n p a t)
    (hw : (64*n+30)*n*p+(2*n+9)*(t+(j+1)) ≤ n*(W*p)) :
    64*a*p + 2*(j+1) ≤ W*p := by
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < n)
  unfold Allowed at ha
  nlinarith only [ha,hw,Nat.zero_le (a*p),Nat.zero_le j]

theorem Run.ledger (h : Run n p t j m l) (hn : 8 ≤ n)
    (hw : (64*n+30)*n*p+(2*n+9)*(t+j) ≤ n*(W*p)) :
    l ≤ m ∧ Budget p W j (m-l) := by
  induction h with
  | stop =>
    rw [Nat.sub_self]
    exact ⟨le_rfl,Budget.empty⟩
  | @step a b t j m l hr ha _ _ _ ih =>
    obtain ⟨hl,hb⟩ := ih (by rwa [show t+1+j=t+(j+1) by omega])
    refine ⟨by omega,?_⟩
    rw [show m+b-l=m-l+b by omega]
    exact Budget.step (hr.bounds hn).2.2.1 (pay hn ha hw) hb

private theorem finish (hn : 8 ≤ n) (hp : 4*n^2 ≤ p) :
    (64*n+30)*n*p+(2*n+9)*(0+duration n p) ≤ n*(energy n*p) := by
  unfold duration energy
  have hh := Nat.mul_le_mul_left (2*n+9) hp
  nlinarith only [hh,Nat.mul_le_mul_right p hn,Nat.zero_le p,Nat.zero_le (n^2*p)]

theorem schedule_budget (hn : 8 ≤ n) (hp : 4*n^2 ≤ p) (hw : energy n ≤ W) :
    Budget p W (duration n p) (first n p-10) :=
  ((Run.schedule hn p).ledger hn ((finish hn hp).trans
    (Nat.mul_le_mul_left n (Nat.mul_le_mul_right p hw)))).2

theorem total_gain (n p : ℕ) : capacity n*p ≤ 2*(first n p-10) := by
  rw [first,capacity,show 10+16*n^2+4*(n-1)*n*(n+1)*(32*n*p)-10 =
    16*n^2+4*(n-1)*n*(n+1)*(32*n*p) by omega]
  nlinarith only [Nat.zero_le (n^2)]

theorem input_le_capacity (n : ℕ) : input n ≤ capacity n := by
  have hs : n-1 ≤ n := Nat.sub_le _ _
  calc
    _ = 256*(n-1)^2*(n-1)*(n-1) := by unfold input; ring
    _ ≤ 256*n^2*(n-1)*(n+1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)))
        (by omega)
    _ = _ := rfl

/-- Both the raw capacity and every smaller positive input exponent are covered. -/
theorem schedule_barrier {A : ℕ} (hn : 8 ≤ n) (hp : 4*n^2 ≤ p) (hw : energy n ≤ W)
    (ha : 0 < A) (hc : A ≤ capacity n) :
    √8 < (W:ℝ) / √(2*(A:ℝ)) := by
  exact (schedule_budget hn hp hw).barrier (lt_of_lt_of_le (by positivity) hp)
    ha ((Nat.mul_le_mul_right p hc).trans (total_gain n p))

theorem coefficient_strict (hn : 8 ≤ n) :
    √8 < (output n:ℝ) / √(2*(input n:ℝ)) := by
  apply schedule_barrier hn (p := 4*n^2) le_rfl _ _ (input_le_capacity n)
  · unfold energy output
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  · have h : 0 < n-1 := by omega
    unfold input
    positivity

end LogRank.RillRun
