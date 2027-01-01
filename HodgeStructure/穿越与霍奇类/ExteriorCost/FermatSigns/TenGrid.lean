import TenSeven

namespace FermatSigns

def testSign (x : Int) : Prop := x = -3 ∨ x = 3

theorem test_pair (a b c d : Int)
    (_ha : testSign a) (hb : testSign b)
    (hc : testSign c) (hd : testSign d)
    (s : a+b+c+d=0)
    (g : (a+2*b+3*c+4*d) % 5=0) :
    a=d ∧ b=c ∧ a = -b := by
  unfold testSign at *
  omega

theorem counts (a b c d : Nat)
    (g1 : b+c=3) (g2 : a+d=3) (g3 : a+c=3) (_g4 : b+d=3)
    (zero : (a+b)%3=(c+d)%3) :
    (a=3 ∧ b=3 ∧ c=0 ∧ d=0) ∨
    (a=0 ∧ b=0 ∧ c=3 ∧ d=3) := by
  omega

theorem grid_seven (a b c d : Nat)
    (g1 : b+c=3) (g2 : a+d=3) (g3 : a+c=3) (g4 : b+d=3)
    (zero : (a+b)%3=(c+d)%3)
    (f u : Nat → Bool)
    (t : if a=0 then mass (ones u) 6 = d else mass (ones u) 6 = b)
    (h : mass (ones f) 6 = 3)
    (k : mass (ones (swap f u)) 6 = 3) : False := by
  have ht := counts a b c d g1 g2 g3 g4 zero
  exact eliminate_seven f u (by split at t <;> omega) h k

end FermatSigns
