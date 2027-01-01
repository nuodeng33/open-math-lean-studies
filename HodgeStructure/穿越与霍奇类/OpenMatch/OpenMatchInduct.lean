import OpenMatchStep

namespace OpenMatch

open Finset

variable {ι : Type*} [DecidableEq ι]
variable {s : Finset ι} {p q : ι → ι} {x y : ι}

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

theorem open_test (D : System ι M) (hq : Pairs s q)
    (k : ℕ) (hs : s.card = 2*k+2) : ∃ L, Tests D s q L := by
  induction k generalizing s with
  | zero => exact ⟨_,test_pair D hq hs⟩
  | succ k ih =>
    obtain ⟨a,b,ha,hb,hn,he⟩ := first_pair hq (by omega)
    obtain ⟨L,hL⟩ := ih (drop_mates hq ha he) (two_less ha hb hn hs)
    exact ⟨_,test_next hq ha hb hn he (by omega) hL⟩

end OpenMatch
