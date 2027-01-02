module

public import LogRank.OrioleScheduleBlock

/-! The rising part starts with a full block of zero gain. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Oriole

variable {z n p i j m l : ℕ}

namespace Run

theorem ramp (hi : i+1+z ≤ n) (hm : 16*n+10 ≤ m)
    (rest : Run z n p (32*p*(i+1)) j m l) :
    Run z n p 0 (32*p*(i+1)+j) (m+128*p*i*(i+1)) l := by
  induction i generalizing j m with
  | zero =>
    rw [Nat.mul_succ (32*p) 0] at rest
    have hh := block (Rate.rise (by omega : 0+1 ≤ n)) hi
      (Allowed.rise n p 0) (by omega) (by omega) rest
    simpa using hh
  | succ i ih =>
    rw [Nat.mul_succ (32*p) (i+1)] at rest
    have hu : i+1+1 ≤ n := by omega
    have hh := block (Rate.rise hu) hi (Allowed.rise n p (i+1))
      (by omega) (by omega) rest
    have hv := ih (by omega) (by omega) hh
    rw [Nat.mul_succ (32*p) (i+1),Nat.add_assoc (32*p*(i+1))]
    convert hv using 1
    ring

theorem plateau (hi : i+1+z = n) (hp : 1 ≤ p) (hm : 16*n+10 ≤ m)
    (rest : Run z n p (32*n*p) j m l) :
    Run z n p 0 (32*n*p+j) (m+128*p*(n+z)*i) l := by
  have ht : 32*p*(i+1)+32*p*z = 32*n*p := by
    rw [← Nat.mul_add,hi]
    ring
  have htime : 32*p*i < 32*p*(i+1) :=
    Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self i) (by omega)
  have ha := (Allowed.rise n p i).later htime.le
  rw [← ht] at rest
  have hh := block (Rate.rise (by omega : i+1 ≤ n)) hi.le ha (by omega) (by omega) rest
  have hv := ramp hi.le (by omega) hh
  rw [← ht,Nat.add_assoc (32*p*(i+1))]
  convert hv using 1
  rw [show n+z = i+1+z+z by omega]
  ring

end Run

end LogRank.Oriole
