import AllScales

namespace DyadicBit

def four (n a b c d k : ℕ) : ℕ :=
  (a*k)%n + (b*k)%n + (c*k)%n + (d*k)%n
def three (n a b c k : ℕ) : ℕ :=
  (a*k)%n + (b*k)%n + (c*k)%n
abbrev crossed (N r s t z : ℕ) : Prop :=
  (r = N ∧ s = 2*N ∧ t = N ∧ z = N) ∨
  (r = 2*N ∧ s = N ∧ t = N ∧ z = N) ∨
  (r = 3*N ∧ s = 2*N ∧ t = 3*N ∧ z = 2*N) ∨
  (r = 2*N ∧ s = 3*N ∧ t = 3*N ∧ z = 2*N)

theorem fifteen : ∀ i : Fin 15, let k := i.val
    k % 3 ≠ 0 → k % 5 ≠ 0 →
    (2*1%15 = 2 ∧ 2*4%15 = 8 ∧ 2*5%15 = 10) ∧
    crossed 15 (four 15 1 4 5 5 k) (four 15 1 4 5 5 (2*k))
      (four 15 1 4 2 8 k) (three 15 1 2 12 k) := by decide +kernel

theorem sixteen : ∀ i : Fin 16, let k := i.val
    k % 2 = 1 →
    (13*1%16 = 13 ∧ 13*7%16 = 11 ∧ 13*3%16 = 7 ∧ 13*5%16 = 1) ∧
    crossed 16 (four 16 1 7 3 5 k) (four 16 1 7 3 5 (13*k))
      (four 16 1 7 1 7 k) (three 16 1 7 8 k) := by decide +kernel

def hP (k : ℕ) := 3 - four 16 1 7 3 5 k / 16
def hZ (k : ℕ) := 2 - three 16 1 7 8 k / 16

theorem determinantTable : ∀ i : Fin 16, let k := i.val
    k % 2 = 1 →
    hP k = hZ k + hZ (3*k) ∧
    hP (3*k) = hZ (3*k) + hZ (15*k) ∧
    hP (7*k) = hP k ∧ hZ (7*k) = hZ k ∧
    hZ (9*k) = hZ (15*k) ∧
    hP (13*k) + hP (3*k) = 2 ∧
    (hP k = 1 ↔ hP (3*k) ≠ 1) := by decide +kernel

theorem lowerPieces : ∀ n : Fin 9, ∀ i : Fin 8, let k := i.val
    (n.val=2 ∨ n.val=4 ∨ n.val=8) → k%2=1 →
    four n.val 1 7 3 5 k = 2*n.val := by decide +kernel

theorem normData :
    16 * 2 * (4^2-4*2)^2 = (2:ℕ)^11 ∧
    24^2 * 32^4 * 2^11 < (7:ℕ)^2 * (4^4)^2 * 25^4 ∧
    3^2%16 = 9 ∧ 5^2%16 = 9 ∧ 3^4%16 = 1 ∧ 5^4%16 = 1 := by decide +kernel

end DyadicBit
