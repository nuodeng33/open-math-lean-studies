import PolarFinal

namespace Polar

/- The degree-19 relation is tested on the full degree-19 simplex.
  This is separate from the homogeneous Macaulay rank calculation. -/
def null0 : Row := [13,24,15,25,6,12,8,8,0,3,24,20,15,12,7,19,17,4,20,14,6,25,24,9,23,0,21,26,23,5,20,7,6,6,24,26,15,14,27,18,29,6,10,17,18,0,27,17,17,10,4,17,15,25,12,29,16,28,1,5,11,7,23,28,1,0,13,14,3,28,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def null1 : Row := [21,8,26,11,8,24,29,6,22,3,16,6,8,20,13,9,3,9,0,11,8,12,18,11,14,24,8,5,14,11,27,8,21,9,20,19,27,25,8,6,30,6,21,16,16,13,8,3,18,3,5,30,14,13,22,18,3,8,24,13,22,2,0,17,15,0,9,24,14,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def null2 : Row := [2,12,10,22,6,26,5,22,24,7,10,6,19,6,5,6,27,20,29,19,4,6,3,10,6,12,12,19,18,30,11,19,28,3,10,15,17,0,7,3,25,6,0,10,30,4,1,4,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def bezout (x y : ℕ) : Bool :=
  let p := (x,y,1)
  let d := ap (mons 12) p
  (jacC 0 p * inner null0 d + jacC 1 p * inner null1 d +
     jacC 2 p * inner null2 d) % 31 == 1

def simplexRow (x : ℕ) := (List.range (20-x)).all (bezout x)
set_option maxRecDepth 3500
set_option maxHeartbeats 4000000
theorem row0 : simplexRow 0 = true := by decide +kernel
theorem row1 : simplexRow 1 = true := by decide +kernel
theorem row2 : simplexRow 2 = true := by decide +kernel
theorem row3 : simplexRow 3 = true := by decide +kernel
theorem row4 : simplexRow 4 = true := by decide +kernel
theorem row5 : simplexRow 5 = true := by decide +kernel
theorem row6 : simplexRow 6 = true := by decide +kernel
theorem row7 : simplexRow 7 = true := by decide +kernel
theorem row8 : simplexRow 8 = true := by decide +kernel
theorem row9 : simplexRow 9 = true := by decide +kernel
theorem row10 : simplexRow 10 = true := by decide +kernel
theorem row11 : simplexRow 11 = true := by decide +kernel
theorem row12 : simplexRow 12 = true := by decide +kernel
theorem row13 : simplexRow 13 = true := by decide +kernel
theorem row14 : simplexRow 14 = true := by decide +kernel
theorem row15 : simplexRow 15 = true := by decide +kernel
theorem row16 : simplexRow 16 = true := by decide +kernel
theorem row17 : simplexRow 17 = true := by decide +kernel
theorem row18 : simplexRow 18 = true := by decide +kernel
theorem row19 : simplexRow 19 = true := by decide +kernel

theorem simplex : ∀ x y : ℕ, x + y < 20 → bezout x y = true := by
  intro x y hx
  have hp : x < 20 := by omega
  have hs : simplexRow x = true := by
    have hs : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=14 ∨ x=15 ∨ x=16 ∨ x=17 ∨ x=18 ∨ x=19 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact row0
    · exact row1
    · exact row2
    · exact row3
    · exact row4
    · exact row5
    · exact row6
    · exact row7
    · exact row8
    · exact row9
    · exact row10
    · exact row11
    · exact row12
    · exact row13
    · exact row14
    · exact row15
    · exact row16
    · exact row17
    · exact row18
    · exact row19
  exact List.all_eq_true.mp hs y (List.mem_range.mpr (by omega))

theorem arithmetic :
    (∀ x y : ℕ, x + y < 20 → bezout x y = true) ∧
    (support=true ∧ boundary=true ∧ Indep Q4 15 ∧
    (baseRows.length=24 ∧ (baseRows.all fun r => inner r Q % 31 == 0)=true) ∧
    Indep baseRows 24 ∧ Residue.linearChecks=true ∧ Residue.opens=true ∧
    Indep Residue.atFive 21 ∧
    ∀ x y z q t, (x,y,z,q,t) ∈ Residue.jobs →
      ∀ i, coeff (Residue.combine (Residue.conv x y) (Residue.conv Residue.P q)) i % 31 =
                coeff z i) := by
  exact ⟨simplex, certificate⟩

end Polar
