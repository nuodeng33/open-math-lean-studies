import PoleLiftHighest

namespace PoleLift

def gval (x : ℚ) : ℚ := x^4-17*x^3+99*x^2-223*x+140
def gder (x : ℚ) : ℚ := 4*x^3-51*x^2+198*x-223
def gsecond (x : ℚ) : ℚ := 12*x^2-102*x+198

def hval (x : ℚ) : ℚ := bval x^3*gval x
def hder (x : ℚ) : ℚ := 3*bval x^2*bder x*gval x+bval x^3*gder x
def hsecond (x : ℚ) : ℚ :=
  (6*bval x*bder x^2+3*bval x^2*(30*x+10))*gval x+
  6*bval x^2*bder x*gder x+bval x^3*gsecond x

theorem fifth_split (x : ℚ) : fval x = 5*x*gval x := by
  rw [split_form]
  unfold gval
  ring

def third (x : ℚ) : ℚ :=
  (hsecond x * fder x ^ 2 - 3*hder x*fsecond x*fder x +
    hval x*(3*fsecond x^2 - (300*x^2-2040*x+2970)*fder x))/(2*fder x^5)

set_option maxHeartbeats 1500000 in
theorem actual_third :
    value (fun x c => c*third x) = 29/700 := by
  norm_num [value,third,hval,hder,hsecond,gval,gder,gsecond,bval,bder,fder,fsecond]

theorem third_nonzero : value (fun x c => c*third x) ≠ 0 := by
  rw [actual_third]
  norm_num

theorem threshold_test :
    (orderBound 2 5 3 = 2 ∧ first (fun _ => 1) ≠ 0 ∧ first bval = 0 ∧
      ∀ a b c : ℚ, square_test (fun x => a*x^2 + b*x + c) (fun x => 2*a*x+b) = 0) ∧
     value (fun x c => c*third x) ≠ 0 :=
  ⟨first_two_hypotheses,third_nonzero⟩

end PoleLift
