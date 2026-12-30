import Std

/-!
Numerical implication of the coefficients in the direct 32-letter calculation.
The coefficient lists are explicit inputs, not inferred by Lean from Chern classes.
-/
namespace Kummer.Million

def jet (x : Rat) : List Rat → Rat × Rat
  | [] => (0,0)
  | c :: cs => let (v, w) := jet x cs
               (c + x*v, v + x*w)

def n : Rat := 1000000
def b : Rat := 2160
def nu : Rat := 3/2 + 4*b^2
def x : Rat := 167348/10^12
def mass := jet x [
   1,
   0,
   28000000000000,
   0,
   314999790000093000000000000,
   0,
   1574996850001994999580000028000000000000,
   0,
   2756238975018847482150009960246871000441000000000000]
def point := jet x [
   0,
   -36000000000000,
   -125999818000000000000,
   -944999370000161000000000000,
   -2834993070004808998374000000000000,
   -8504982990012788995548000644000000000000,
   -21262412587627417418782521755998138000000000000,
   -24806150775168682343130084530224863003249000000000000,
   -49612180275865303697056194573827328217601968248000000000000]
def old := jet x [
   1000000,
   3500000000000,
   26249991250000000000,
   78749947500015750000000000,
   236249685000152249968500000000000,
   590623818750800624790000017500000000000,
   689060432814934686102187877999966750000000000,
   1378119487509397491180004837873520500199500000000000,
   0]

def A : Rat := mass.1
def C : Rat := point.1
def H : Rat := old.1
def d : Rat := (point.2*A-C*mass.2)/(8*A^2)
def upper : Rat := 10*n - 1 + nu - C/A
def gainSq : Rat := 4*nu*x*d^2*A^2/(upper^2*(9/8)*H^2)
def q : Rat := 459067/10^6

set_option maxRecDepth 3000
set_option maxHeartbeats 800000
theorem positive :
    nu=37324803/2 ∧ 0<A ∧ C<0 ∧ 0<H ∧ d<0 ∧ 0<upper := by decide +kernel

theorem strict :
    q^2 < gainSq ∧
    (4590674460/10^10 : Rat)^2 < gainSq ∧
    gainSq < (4590674461/10^10 : Rat)^2 := by decide +kernel

theorem averages :
    q/14=459067/14000000 ∧
    (5+q)/19=5459067/19000000 := by decide +kernel

#print axioms positive
#print axioms strict
#print axioms averages
end Kummer.Million
