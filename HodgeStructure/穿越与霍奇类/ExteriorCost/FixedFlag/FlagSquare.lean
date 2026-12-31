import FlagTerminal

namespace FixedFlag

def cost (x y z : ℕ) : ℕ := (x^2 + 3*x + 2*y + 5)^2 + 8*z

theorem square (x y z : ℕ) :
    8 * threshold x y z + (4*x^2 + 12*x + 1) = cost x y z := by
  have hp : 2 * surface x y = 2 * y + x * (x+1) := by
    rw [surface, Nat.mul_add, twice]
  let p := surface x y
  calc
    _ = (2 * p)^2 + (4*x+10)*(2*p) + 8*z + 8*x + 24 +
        (4*x^2 + 12*x + 1) := by
          unfold threshold three
          change 8 * (x + p + 3 + (z + ((x+1) * p + triangle p))) + _ = _
          rw [Nat.mul_add, Nat.mul_add 8 z, Nat.mul_add 8 ((x+1)*p),
              show 8 * triangle p = 4 * (p * (p+1)) by
                rw [show 8 = 4 * 2 by rfl, Nat.mul_assoc, twice]]
          ring
    _ = _ := by
          change 2 * p = _ at hp
          rw [hp]
          unfold cost
          ring

theorem budget {f : Flag} (h : Higher f) {m : ℕ}
    (hm : cost (f.c 0) (f.u 0) (f.t 0) ≤ 8*m) (d : ℕ) :
    ∀ j, m ≤ j → h.row d j = 0 := by
  apply thickness h _ d
  have hs := square (f.c 0) (f.u 0) (f.t 0)
  omega

theorem necessary {f : Flag} (h : Higher f) {m d : ℕ}
    (hn : ∃ j, m ≤ j ∧ 0 < h.row d j) :
    8*m + 4*(f.c 0)^2 + 12*f.c 0 + 9 ≤ cost (f.c 0) (f.u 0) (f.t 0) := by
  have ht := obstruction h hn
  have hs := square (f.c 0) (f.u 0) (f.t 0)
  omega

end FixedFlag
