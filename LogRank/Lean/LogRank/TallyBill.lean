module

public import LogRank.TallyTrace

/-! Exact cancellation of new basis addresses in the two recursive calls. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tally

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}


def reads (t k : ℕ) := 2^t - k

def bill (h t k : ℕ) := t*2^t + (5*(2^t-1)-2*t) + h*reads t k

theorem replenish {a : ℕ} (hu : k+a ≤ 2^t) :
    a + reads t (k+a) = reads t k ∧
    t+1+h*a + bill h t (k+a) = t+1 + bill h t k := by
  have he : a + reads t (k+a) = reads t k := by unfold reads; omega
  refine ⟨he,?_⟩
  unfold bill
  rw [← he,mul_add h]
  ac_rfl

theorem branch_reads {a : ℕ} (hu : k ≤ 2^t) (hv : a ≤ 2^t) :
    reads t k + reads t a = reads (t+1) (k+a) := by
  unfold reads
  rw [pow_succ]
  omega

theorem branch_bill {a : ℕ} (hu : k ≤ 2^t) (hv : a ≤ 2^t) :
    1 + (k+a + (t+1 + bill h t k) + (t+1 + bill h t a)) ≤
      bill h (t+1) (k+a) := by
  have hp : 0 < 2^t := by positivity
  have hs : 2^(t+1)-1 = (2^t-1)+(2^t-1)+1 := by rw [pow_succ]; omega
  have ht : (t+1)*2^(t+1) = t*2^t + t*2^t + (2^t+2^t) := by rw [pow_succ]; ring
  unfold bill
  rw [← branch_reads hu hv, ht, hs, mul_add h]
  have hu' := Nat.lt_two_pow_self (n := t)
  omega

/-- The count used at the root. -/
theorem bill_le (h t k : ℕ) : bill h t k ≤ (t+h+5)*2^t := by
  have hs : 5*(2^t-1)-2*t ≤ 5*2^t := by omega
  have hu := Nat.mul_le_mul_left h (show reads t k ≤ 2^t from Nat.sub_le _ _)
  unfold bill
  refine (Nat.add_le_add (Nat.add_le_add_left hs _) hu).trans_eq ?_
  ring

end LogRank.Tally
