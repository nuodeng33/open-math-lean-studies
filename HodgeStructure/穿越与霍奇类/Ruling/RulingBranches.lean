import RulingEven

namespace RulingTrace
open Finset Equiv
noncomputable section

variable {I : Type*} {G : Type*} [AddCommGroup G] (c : DoubleCover G)

def localWeight (q : Positions I c → ℤˣ) (d : Blocks I c → G)
    (i : Blocks I c) : ℤˣ :=
  (q (i,false) * q (i,true)) *
  ((q (i,false) * c.eval (-d i)) * (q (i,true) * c.eval (d i))) * c.eval (-d i)

theorem reduce_sign (q : Positions I c → ℤˣ) (d : Blocks I c → G) (i : Blocks I c) :
    localWeight c q d i = c.eval (d i) := by
  unfold localWeight
  rw [phase_neg]
  let a := q (i,false)
  let b := q (i,true)
  let u := c.eval (d i)
  change a*b*((a*u)*(b*u))*u = u
  calc
    _ = (a*b)*(a*b)*(u*u)*u := by ac_rfl
    _ = _ := by rw [Int.units_mul_self,Int.units_mul_self, one_mul,one_mul]

variable {L : Type*} [Fintype L]

variable [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]

def branchSum (q : L → Positions I c → ℤˣ) (w : Wds I c) : ℤ :=
  ∑ z : L, ∑ d : Blocks I c → G,
    (↑(∏ i, localWeight c (q z) d i) : ℤ) * delta (origin I c) (action c d w)

theorem combine (q : L → Positions I c → ℤˣ) :
    branchSum c q = fun w => (Fintype.card L : ℤ) * traceTable I c w := by
  funext w
  simp only [branchSum, reduce_sign,Finset.sum_const,card_univ,nsmul_eq_mul]
  rfl

theorem positive_reading [Nonempty L] (q : L → Positions I c → ℤˣ) :
    ∃ m : ℤ, 0 < m ∧ ∀ w : Wds I c, alternate (branchSum c q) w =
      delta (origin I c) w * m := by
  rw [combine]
  exact orientation c _ (by positivity)

def sheet (x : Bool) : ℤˣ := if x then -1 else 1

theorem all_sheets :
    branchSum c (fun z : Positions I c → Bool => fun x => sheet (z x)) =
      fun w => (2 : ℤ) ^ (Fintype.card I * Fintype.card G) * traceTable I c w := by
  rw [combine,Fintype.card_fun,Fintype.card_bool,size]
  simp

end
end RulingTrace
