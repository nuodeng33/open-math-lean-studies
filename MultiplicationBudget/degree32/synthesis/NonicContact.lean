import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

namespace MF25.NonicContact
variable {K : Type*} [Field K] [CharZero K]

theorem large_mark_class (i a s r C : K)
    (ha : a ≠ 0) (hs : s= -i/(32*a^2))
    (hC : C= -a*s^6*(3*r^2+6*r-7)/16) :
    a^11*C/(-1736/9)=9*i^6*(3*r^2+6*r-7)/(1736*16*32^6) := by
  rw [hC,hs]
  field_simp

theorem nonic_residue_not_eleventh :
    ∀ z : ZMod 23, z^11 ≠ 2 := by decide

theorem small_pole_rel (i j : ℕ) (h : 7*i=11*j) : 11 ∣ i ∧ 7 ∣ j := by omega

theorem pullback_odd (f p g d : ℤ) (h : f*p=d*g) (hd : d=1 ∨ d= -1)
    (hp : Odd p) : Odd f ↔ Odd g := by
  have he : Odd (f*p) ↔ Odd (d*g) := by rw [h]
  rcases hd with rfl | rfl <;> simpa [Int.odd_mul,hp] using he

end MF25.NonicContact
#print axioms MF25.NonicContact.large_mark_class
#print axioms MF25.NonicContact.nonic_residue_not_eleventh
#print axioms MF25.NonicContact.small_pole_rel
#print axioms MF25.NonicContact.pullback_odd
