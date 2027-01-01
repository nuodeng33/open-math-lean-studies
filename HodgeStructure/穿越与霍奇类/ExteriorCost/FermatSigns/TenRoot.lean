import TenFour

namespace FermatSigns

def separated (n a b c d e : Nat) : Prop :=
  a+2≤n ∨ b+2≤n ∨ c+2≤n ∨ d+2≤n ∨ e+2≤n

theorem roots_seventy (a b c d e f : Nat)
    (_ha : a ≤ 3) (_hb : b ≤ 1) (_hc : c ≤ 2) (_hd : d ≤ 1)
    (_he : e ≤ 1) (_hf : f ≤ 1) (lo : a+b+c+d+e+f ≥ 2) :
    separated (a+b+c+d+e+f) (2*a+f) (3*c+f) (7*d) (5*b+c) (a+c+e+f) := by
  unfold separated
  omega

theorem roots_first (a b c d e : Nat)
    (_ha : a ≤ 1) (_hb : b ≤ 1) (_hc : c ≤ 1) (_hd : d ≤ 1)
    (_he : e ≤ 2) (lo : a+b+c+d+e ≥ 2) :
    separated (a+b+c+d+e) (b+c+2*d) (2*a+e) (b+3*c) (3*b+d) (4*d) := by
  unfold separated
  by_cases p : a=0 <;> by_cases q : b=0 <;> omega

theorem roots_second (a b c d e f : Nat)
    (_ha : a ≤ 1) (_hb : b ≤ 11) (_hc : c ≤ 2) (_hd : d ≤ 3)
    (_he : e ≤ 7) (_hf : f ≤ 2) (lo : a+b+c+d+e+f ≥ 2) :
    separated (a+b+c+d+e+f) (d+3*e) (c+5*d+e) (5*c+2*e)
      (2*b+f) (19*a+c+d) := by
  unfold separated
  by_cases p : a=0 <;> by_cases q : c=0 <;> by_cases r : d≤1 <;> omega

def productN : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * productN n

theorem multiplicities :
    productN 7 = productN 3 * productN 2 * 420 ∧
    productN 4 = productN 2 * 12 ∧
    productN 24 = productN 11 * productN 2 * productN 3 * productN 7 *
      productN 2 * 128501493120 ∧
    128501493120 = 2^7*3^3*5*7*11*13*17*19*23 := by
  decide

end FermatSigns
