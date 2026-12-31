import PoleLiftQuintic

namespace PoleLift

def value (H : ℚ → ℚ → ℚ) : ℚ :=
  H 0 (223/285) + H 1 (39/50) + H 4 (33/35) +
  H 5 (293/310) + H 7 (387/410)

def first (t : ℚ → ℚ) : ℚ := value fun x c => c*t x/fder x

def second (t u : ℚ → ℚ) : ℚ :=
  value fun x c => c*(u x*fder x - t x*fsecond x)/(fder x)^3

theorem first_read : first (fun _ => 1) = 26947/126782250 := by
  norm_num [first,value,fder]

theorem first_zero : first bval = 0 := by
  norm_num [first,value,bval,fder]

theorem first_nonzero : first (fun _ => 1) ≠ 0 := by
  rw [first_read]
  norm_num

def square_test (t u : ℚ → ℚ) : ℚ :=
  second (fun x => bval x ^ 2 * t x)
    (fun x => 2*bval x*bder x*t x+bval x^2*u x)

set_option maxHeartbeats 1200000 in
theorem all_quadratics (a b c : ℚ) :
    square_test (fun x => a*x^2 + b*x + c) (fun x => 2*a*x+b) = 0 := by
  norm_num [square_test,second,value,bval,bder,fder,fsecond]
  ring

theorem equal_degree :
    first (fun _ => 1) ≠ 0 ∧ first bval = 0 ∧
    ∀ a b c : ℚ, square_test (fun x => a*x^2 + b*x + c) (fun x => 2*a*x+b) = 0 :=
  ⟨first_nonzero,first_zero,all_quadratics⟩

end PoleLift
