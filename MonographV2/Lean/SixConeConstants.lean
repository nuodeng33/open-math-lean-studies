import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic
namespace ChapterSixVolume
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def sixShiftRows : List ℕ := [28,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,3]
def sixShiftWeight (j:ℕ) : ℕ := (if j%2=0 then 16 else 14)-j/2
def sixCoeffSum (i hi:ℕ) : ℚ :=
  ((List.range (hi+1)).filter (fun m=>i≤m)).foldl (fun a m=>a+(Nat.choose m i:ℚ)/16^(m-i)) 0

def sixShiftBound (j : ℕ) (r : ℚ) : ℚ :=
  let i := j/2
  let D : ℚ := 68/5
  let C : ℚ := 57
  let b : ℚ := C/9
  if j%2=0 then D^(16-i)*(sixCoeffSum i 14+(15-i:ℕ)*(Nat.choose 16 i:ℚ)/16^(16-i))
  else if j=25 then r else
    50*D^(14-i)*sixCoeffSum i 11+
      (Nat.choose 12 i:ℚ)*(D/16)^(12-i)*r+
      (12-i:ℕ)*(Nat.choose 13 i:ℚ)*(D/16)^(13-i)*b+
      (Nat.choose 14 i:ℚ)*(Nat.choose (13-i) 2:ℚ)*(D/16)^(14-i)

theorem sixShiftBounds_all :
    ∀ i:Fin 24, sixShiftBound sixShiftRows[i.val]! (57^2)≤(57:ℚ)^sixShiftWeight sixShiftRows[i.val]! := by
  decide +kernel

theorem sixShiftBounds_28 :
    sixShiftBound 28 (57^2)≤(21/250:ℚ)*57^2 := by decide +kernel

theorem sixShiftBounds_extra :
    (68/5:ℚ)^3>50^2 ∧ (1:ℚ)≤57^3 ∧ (68/5:ℚ)/16≤57^4 := by decide +kernel

#print axioms sixShiftBounds_all
#print axioms sixShiftBounds_28
#print axioms sixShiftBounds_extra
end ChapterSixVolume
