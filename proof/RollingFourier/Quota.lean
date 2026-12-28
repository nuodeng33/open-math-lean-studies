module
public import RollingFourier.SupportCount

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset
noncomputable section

/-- Counters of the actual try-next-unread-proposal algorithm. At a
candidate before quota, a successful trial coin reads the next unused
proposal even if subsequently rejected. At quota or on heads=false,
the counters do not change. -/
structure TrialCounters where
  accepted : ℕ
  rejected : ℕ
  tried : ℕ

def TrialCounters.zero : TrialCounters := ⟨0,0,0⟩

def TrialCounters.step (W : ℕ) (coin permitted : Bool) (s : TrialCounters) : TrialCounters :=
  if s.accepted < W ∧ coin = true then
    if permitted then ⟨s.accepted+1,s.rejected,s.tried+1⟩
    else ⟨s.accepted,s.rejected+1,s.tried+1⟩
  else s

/-- permitted may depend on the complete earlier history and the next
unread proposal. The counter recursion preserves the deterministic
properties regardless of how such a permissible choice is computed. -/
def trialRun (W : ℕ) (coin : ℕ → Bool)
    (permitted : ℕ → TrialCounters → Bool) : ℕ → TrialCounters
  | 0 => TrialCounters.zero
  | n+1 => let s := trialRun W coin permitted n
    s.step W (coin n) (permitted n s)

lemma trialRun_invariant (W : ℕ) (coin : ℕ → Bool)
    (allowed : ℕ → TrialCounters → Bool) (n : ℕ) :
    (trialRun W coin allowed n).tried =
      (trialRun W coin allowed n).accepted+(trialRun W coin allowed n).rejected := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [trialRun,TrialCounters.step]
    split
    · split <;> simp_all <;> omega
    · exact ih

lemma trialRun_accepted_bound (W : ℕ) (coin : ℕ → Bool)
    (allowed : ℕ → TrialCounters → Bool) (n : ℕ) :
    (trialRun W coin allowed n).accepted ≤ W := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    simp only [trialRun,TrialCounters.step]
    split
    · split <;> simp_all 
    · exact ih

lemma trialRun_accepted_mono (W : ℕ) (coin : ℕ → Bool)
    (allowed : ℕ → TrialCounters → Bool) (n : ℕ) :
    (trialRun W coin allowed n).accepted ≤ (trialRun W coin allowed (n+1)).accepted := by
  simp only [trialRun,TrialCounters.step]
  split
  · split <;> simp
  · exact le_rfl

/-- If quota has not been reached, every coin in the supplied candidate
prefix was used as a trial. This identity permits the ordinary lower
bound on the count of trial coins even though the stopping time depends
on the rejection history. -/
lemma unfilled_trials_equal_coins (W : ℕ) (coin : ℕ → Bool)
    (allowed : ℕ → TrialCounters → Bool) (n : ℕ)
    (hunfilled : (trialRun W coin allowed n).accepted < W) :
    (trialRun W coin allowed n).tried = ∑ i ∈ range n, if coin i then 1 else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hprev := (trialRun_accepted_mono W coin allowed n).trans_lt hunfilled
    specialize ih hprev
    rw [sum_range_succ]
    simp only [trialRun,TrialCounters.step]
    by_cases hc : coin n = true
    · simp [hprev,hc]
      split <;> simp [ih]
    · have hc' : coin n = false := Bool.eq_false_iff.2 hc
      simp [hc',ih]

/-- Exact quota-filling conclusion: if at least 3W/2 candidate coins
succeed and fewer than W/2 trials have been rejected, the original
algorithm fills the pool. The paper's stronger rejection threshold
10^-4 W easily implies this. -/
theorem quota_filled (W : ℕ) (coin : ℕ → Bool)
    (allowed : ℕ → TrialCounters → Bool) (n : ℕ)
    (hcoins : 3*W ≤ 2*(∑ i ∈ range n, if coin i then 1 else 0))
    (hreject : 2*(trialRun W coin allowed n).rejected < W) :
    (trialRun W coin allowed n).accepted = W := by
  have hle := trialRun_accepted_bound W coin allowed n
  by_contra! h
  have hlt : (trialRun W coin allowed n).accepted < W := by omega
  have htry := unfilled_trials_equal_coins W coin allowed n hlt
  have hinv := trialRun_invariant W coin allowed n
  omega

end
end MultiplicationBudget.RollingFourier
