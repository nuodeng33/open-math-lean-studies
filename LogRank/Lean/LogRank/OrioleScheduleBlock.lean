module

public import LogRank.OrioleScheduleBase

/-! Admissibility of the rising steps and the concluding block. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Oriole

variable {z n p i a b h t j m l : ℕ}

theorem square_room (hz : 8 ≤ z) (hn : n = z^2) : 1+z ≤ n := by
  nlinarith only [hz,hn]

theorem Rate.tail (hn : 8 ≤ n) : Rate n 1 4 := by
  unfold Rate
  omega

theorem Rate.rise (hi : i+1 ≤ n) : Rate n (i+1) (8*i) := by
  refine ⟨by omega,hi,by omega,by omega,?_⟩
  rw [show 16*(i+1)-6 = 16*i+10 by omega]
  have h₂ : 2*n-1+1 = 2*n := by omega
  linarith only [hi,congrArg (fun u => (16*i+10)*u) h₂,Nat.zero_le i]

theorem Allowed.rise (n p i : ℕ) : Allowed n p (i+1) (32*p*i) := by
  unfold Allowed
  ring_nf
  omega

theorem Allowed.later (ha : Allowed n p a t) {u : ℕ} (htu : t ≤ u) :
    Allowed n p a u :=
  ha.trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ htu))

namespace Run

theorem block (hr : Rate n a b) (hc : a+z ≤ n) (ha : Allowed n p a t)
    (hm : 10 ≤ m) (hf : 16*a ≤ m+b+3) (rest : Run z n p (t+h) j m l) :
    Run z n p t (h+j) (m+h*b) l := by
  induction h generalizing t with
  | zero => simpa using rest
  | succ h ih =>
    rw [Nat.succ_add,Nat.succ_mul,← Nat.add_assoc]
    rw [show t+(h+1) = t+1+h by omega] at rest
    apply step hr hc ha (by omega) (by omega)
    exact ih (ha.later (Nat.le_succ _)) rest

end Run

end LogRank.Oriole
