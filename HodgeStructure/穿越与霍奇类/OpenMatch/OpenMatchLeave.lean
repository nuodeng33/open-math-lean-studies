import OpenMatchPackage

namespace OpenMatch

open Finset

variable {ι : Type*} [DecidableEq ι]
variable {s : Finset ι} {p q : ι → ι} {x y : ι}

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

variable {z : ι} {U : Submodule ℚ M}

theorem anchored (D : System ι M) (hd : Keeps D z U)
    (hq : Pairs s q) (hz : z ∈ s) (k : ℕ) (hs : s.card = 2*k+2) :
    ∃ L, Tests D s q L ∧ Saved U L := by
  induction k generalizing s with
  | zero => exact ⟨_,test_pair D hq hs,fun _ hv => hv⟩
  | succ k ih =>
    obtain ⟨a,b,ha,hb,hn,he,hm⟩ := away_pair hq hz (by omega)
    obtain ⟨L,hL,hL'⟩ := ih (drop_mates hq ha he) hm (two_less ha hb hn hs)
    exact ⟨_,test_next hq ha hb hn he (by omega) hL,preserve hd hL' hm⟩

end OpenMatch
