import PoleLiftGrade
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

namespace PoleLift

def bval (x : ℚ) : ℚ := 5*x^3 + 5*x^2 - 145*x + 285
def bder (x : ℚ) : ℚ := 15*x^2 + 10*x - 145
def rval (x : ℚ) : ℚ := 5*x^3 - 111*x + 223
def rder (x : ℚ) : ℚ := 15*x^2 - 111
def fval (x : ℚ) : ℚ := 5*x*(x-1)*(x-4)*(x-5)*(x-7)
def fder (x : ℚ) : ℚ := 25*x^4 - 340*x^3 + 1485*x^2 - 2230*x + 700
def fsecond (x : ℚ) : ℚ := 100*x^3 - 1020*x^2 + 2970*x - 2230

theorem wronskian (x : ℚ) : bval x*rder x - rval x*bder x = fder x := by
  unfold bval rder rval bder fder
  ring

theorem split_form (x : ℚ) :
    fval x = 5*x^5 - 85*x^4 + 495*x^3 - 1115*x^2 + 700*x := by
  unfold fval
  ring

theorem contact (x c : ℚ) (hf : fval x = 0) (hc : c * bval x = rval x) :
    bval x*rval x-fval x = c*bval x^2 ∧
    bder x*rval x+bval x*rder x-fder x = 2*c*bval x*bder x := by
  rw [← wronskian,← hc,hf]
  constructor <;> ring

def sample (x c : ℚ) : Prop :=
  fval x = 0 ∧ fder x ≠ 0 ∧ bval x ≠ 0 ∧ c*bval x = rval x

theorem samples :
    sample 0 (223/285) ∧ sample 1 (39/50) ∧ sample 4 (33/35) ∧
    sample 5 (293/310) ∧ sample 7 (387/410) := by
  norm_num [sample,fval,fder,bval,rval]

theorem cubic_discriminant :
    (5:ℚ)^2*(-145)^2 - 4*5*(-145)^3 - 4*5^3*285 -
       27*5^2*285^2 + 18*5*5*(-145)*285 = -12067500 := by norm_num

theorem contact_at_sample {x c : ℚ} (hc : sample x c) :
    bval x*rval x-fval x = c*bval x^2 ∧
    bder x*rval x+bval x*rder x-fder x = 2*c*bval x*bder x :=
  contact x c hc.1 hc.2.2.2

end PoleLift
