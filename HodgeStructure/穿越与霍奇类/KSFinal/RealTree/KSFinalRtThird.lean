import KSFinalRtStar

namespace KSFinal
namespace RealTree

open RealPairs

/-- For the second real quadratic row use J² = 1+√3. -/
def thirdForm (x : Coord) : ℚ :=
  -(x 0)^2 - 3*(x 1)^2 - (x 2)^2 - 3*(x 3)^2 +
    (x 4)^2 + 6*x 4*x 5 + 3*(x 5)^2 + (x 6)^2 + 6*x 6*x 7 + 3*(x 7)^2

def thirdForward (x : Coord) : Coord :=
  let u := x 1
  let v := x 3
  let w := x 5 + x 7
  let z := x 5 - x 7
  ![u-v-w, u+v+z, u+w-z, z+w-v, x 4+3*x 5, x 0, x 6+3*x 7, x 2]

def thirdBack (x : Coord) : Coord :=
  let u := (x 0+x 1+x 2)/3
  let v := (-x 0+x 1-x 3)/3
  let w := (-x 0+x 2+x 3)/3
  let z := (x 1-x 2+x 3)/3
  ![x 5,u,x 7,v,x 4-3*((w+z)/2),(w+z)/2,x 6-3*((w-z)/2),(w-z)/2]

def thirdCarrier : Coord ≃ₗ[ℚ] Coord where
  toFun := thirdForward
  invFun := thirdBack
  left_inv x := by
    funext i
    fin_cases i <;> simp [thirdForward,thirdBack] <;> ring
  right_inv x := by
    funext i
    fin_cases i <;> simp [thirdForward,thirdBack] <;> ring
  map_add' x y := by
    funext i
    fin_cases i <;> simp [thirdForward] <;> ring
  map_smul' r x := by
    funext i
    fin_cases i <;> simp [thirdForward] <;> ring

theorem third_split (x : Coord) : RealPairs.split (thirdCarrier x) = thirdForm x := by
  change RealPairs.split (thirdForward x) = _
  simp [RealPairs.split,thirdForward,thirdForm]
  ring

theorem d_two (x : Coord) :
    RealPairs.split (dCarrier 1 1 (by norm_num) x) = dTrace 2 x := by
  rw [trace_family]
  norm_num

theorem d_five (x : Coord) :
    RealPairs.split (dCarrier 1 2 (by norm_num) x) = dTrace 5 x := by
  rw [trace_family]
  norm_num

end RealTree
end KSFinal
