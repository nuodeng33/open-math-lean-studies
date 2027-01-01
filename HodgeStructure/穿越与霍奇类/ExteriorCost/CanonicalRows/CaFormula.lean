import CaPacked

namespace CanonicalRows

variable {ι V A K : Type} [DecidableEq ι] [Ring A] [Field K] [Algebra K A]
variable (D : Data ι V A K)

def entry (s : Finset ι) (L : A →ₗ[K] K) (t : ℕ) (l : List V) :=
  L (packed D s t l) / (s.card.factorial : K)

theorem formula [CharZero K] (s : Finset ι) (L : A →ₗ[K] K) (h : Reads D s L)
    (n t : ℕ) (l : List V) (m : l.length = 2*n) (a : s.card = l.length + 2*t)
    (top : L (points D s ^ (t+n)) = s.card.factorial) :
    entry D s L t l = (t.factorial : K) * (-1)^n * pf D.pair n l := by
  have e : (s.card.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr s.card.factorial_ne_zero
  unfold entry
  rw [packed_slots _ _ _ _ a,map_nsmul,nsmul_eq_mul,read_slots D s L h n t l m,top,
    div_eq_iff e]
  ring

end CanonicalRows
