import HpCompare

namespace HiggsPower
variable {K : Type*} [Field K] [CharZero K]

def Seen (i s p q r z : K) : Prop :=
    ∃ b c d e : K, Tangent i s (p*z) (q*z^2) (r*z^3) 0 b c d e

theorem readThree (i s p q r : K) (hi : i^2 = -1) (hs : s^2 = 2)
    (a : Seen i s p q r 1) (b : Seen i s p q r (-1)) (c : Seen i s p q r i) :
    p = 0 ∧ q = 0 ∧ r = 0 := by
  have fromT (z : K) (k : Seen i s p q r z) : Quiet i s p q r z := by
    obtain ⟨b,c,d,e,h⟩ := k
    exact ⟨b,c,d,e,(compare _ _ _ _ _ _ _ _ _ _ hi).mp h⟩
  exact rotations i s p q r (fromT _ a) (fromT _ b) (fromT _ c) hi hs

theorem localTest (i s a b c d e : K) (hi : i^2 = -1) (hs : s^2 = 2)
    (t : Tangent i s 0 0 0 a b c d e) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 :=
  unique _ _ _ _ _ _ _ ((compare _ _ _ _ _ _ _ _ _ _ hi).mp t) hi hs

end HiggsPower
