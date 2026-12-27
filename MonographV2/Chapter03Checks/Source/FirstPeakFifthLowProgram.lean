import FirstPeakFifthLowTable

/-! All inputs to the third, fifth, sixth and seventh projections at the coupled small scales. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Fifth.Calc
open MF25.ReflectionSixthPacket Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 27600000
set_option maxRecDepth 76000

def sym (i n : ℕ) := Expr.lit (atom i n)
def nul := Expr.lit []
def one := num 1
def f := sym 5 6
def d := sym 4 0
def p := nul
def x := nul
def r := sym 6 3
def q := sym 7 3
def z := sym 9 6
def a := num (3/8)*sym 0 2
def b := num (-1/8)*sym 8 3
def L (j : ℕ) := Expr.lit (diff 6 T V W j)
def P (j : ℕ) := Expr.lit (diff 6 M T V j)
def O (j : ℕ) := Expr.lit (diff 6 Y T M j)
def U (i : ℕ) := slot W i+(if i=2 then x else nul)+(if i=1 then r else nul)
def gamma := nul-(P 8-slot V 5*p)-r*p

def sum (f g : ℕ → Expr) (i : ℕ) : ℕ → Expr
  | 0 => nul
  | n+1 => sum f g i n+f n*g (i-n)

def joint (f g : ℕ → Expr) (i : ℕ) := sum f g i (i+1)

def withJ (f : ℕ → Expr) (i : ℕ) :=
  (nul-p)*f (i-3)+(nul-x*p)*f (i-1)+gamma*f i

def quad (i : ℕ) :=
  (if 4≤ i then x*x*slot V (i-4) else nul)+num 2*x*r*slot V (i-3)+r*r*slot V (i-2)-
    x*x*slot T i-(joint (slot W) L i+num 2*x*L (i-2)+num 2*r*L (i-1))-withJ U i

def linear (i : ℕ) :=
  joint (slot W) P i+x*P (i-2)+r*P (i-1)+withJ (slot T) i

def lower (i : ℕ) := quad i-z*linear i+z*z*O i

theorem head6 : Expr.agrees 6 (slot T 10) a=true := by decide +kernel
theorem head5 : Expr.agrees 6 (slot T 9) b=true := by decide +kernel

def level (i : ℕ) := lower i-lower 8*slot V i
def nine := level 9-slot V 6*level 11
def beta (i : ℕ) :=
  level i-level 10*(slot V (i-2)-slot V 6*slot V i)-nine*slot V (i-1)+
    q*(P 8*slot V i-P i)
def mix := beta 3-slot W 2*beta 5-slot W 1*beta 6
def N := slot V 4*p-P 7
def F0 (j : ℕ) := Expr.lit (diff 6 M V HH0 j)
def F1 (j : ℕ) := Expr.lit (diff 6 YY1 V HH1 j)
def F2 (j : ℕ) := Expr.lit (diff 6 YY2 V HH2 j)
def six (h : ℕ → Expr) := h 6-f*h 5
def three (h : ℕ → Expr) := h 3-slot W 2*h 5-slot W 1*h 6
def e11 := z*O 11-(P 7-p*slot V 4)+x*p*slot W 2
def e10 := z*O 10-x*(P 8-slot T 9*p)+r*slot W 2*p+
  (slot V 6*P 8-P 6+p*(slot T 7-slot W 1*slot V 6-slot T 10*slot V 5))
def e9 := z*O 9-x*(P 7-p*slot T 8)-r*P 8+
  (slot V 5*P 8-P 5-slot W 2*P 7+
    p*(slot T 6-slot W 0*slot V 6-slot T 9*slot V 5))+r*p*slot T 9
def rem7 := z*O 7-linear 7-slot V 5*e10-slot V 6*e9-
  (slot V 4-slot V 6*slot V 6)*e11
def program : List Expr :=
  [e10,O 11,beta 5,beta 6,rem7,mix,N,six F0,three F0,six F1,three F1,F2 5,six F2,F1 5,F0 5]
def bound : List ℕ := [0,0,0,3,3,6,6,0,6,6,6,0,6,0,0]
def clock (n : ℕ) := Expr.lit [(n,1)]
def letter (i : ℕ) := sym i 0
def tail0 : RP := [(2147483845,35/128), (2147745861,-7/8), (2164260869,1), (70866960389,-2), (36028799166447621,15/16), (1152921506754330629,-1/3)]
def tail1 : RP := [(2147483845,35/384), (2147745861,-7/24), (2164260869,1/3), (70866960389,-2/3), (36028799166447621,5/16)]
def tail2 : RP := [(131,-15/16), (262147,3), (4400193994754,-6), (281477124194306,-2), (18014400656965634,-9/2), (18295876707418117,-5), (1152921507828072453,-20/3)]
def tail3 : RP := [(1073742018,35/128), (1074004034,-7/8), (1090519042,1), (69793218562,-8), (36028798092705794,15/16), (1152921505680588802,-8/3)]
def tail4 : RP := [(1073742018,35/192), (1074004034,-7/12), (1090519042,2/3), (69793218562,-16/3), (36028798092705794,5/8), (1152921505680588802,-8/27)]
def tail5 : RP := []
def tail6 : RP := []
def tail7 : RP := [(2147483845,-35/128), (2147745861,7/8), (2164260869,-1), (36028799166447621,-15/16)]
def tail8 : RP := []
def tail9 : RP := []
def tail10 : RP := []
def tail11 : RP := [(18014399583223810,5)]
def tail12 : RP := []
def tail13 : RP := [(131,41/64), (262147,-2), (18014400656965634,15/2)]
def tail14 : RP := [(1073741955,21/32), (1074003971,-2), (18014401730707458,5)]
def initial : List Expr := [
  num (-1/3),
  num (-1/27),
  num (-8)*letter 4,
  num (-2)*letter 6+num (-1/3)*letter 7+num (1)*letter 8,
  num (-1/3)*letter 6+num (1/3)*letter 8,
  num (35/384)*letter 0*letter 0*letter 0+num (-7/24)*letter 0*letter 2+num (1/3)*letter 3+num (-4/3)*letter 5+num (5/16)*letter 8*letter 8+num (-2/9)*letter 9,
  num (-2/3)*letter 5,
  num (1/3),
  num (-35/192)*letter 0*letter 0*letter 0*letter 4+num (7/12)*letter 0*letter 2*letter 4+num (-2/3)*letter 3*letter 4+num (2)*letter 4*letter 5+num (-5/8)*letter 4*letter 8*letter 8,
  num (-35/128)*letter 0*letter 0*letter 0*letter 4+num (7/8)*letter 0*letter 2*letter 4+num (-1)*letter 3*letter 4+num (-15/16)*letter 4*letter 8*letter 8,
  num (-35/384)*letter 0*letter 0*letter 0+num (7/24)*letter 0*letter 2+num (-1/3)*letter 3+num (4/3)*letter 5+num (-5/16)*letter 8*letter 8,
  num (5/3),
  num (-35/384)*letter 0*letter 0*letter 0+num (7/24)*letter 0*letter 2+num (-1/3)*letter 3+num (-5/16)*letter 8*letter 8,
  num (5)*letter 4,
  num (2)*letter 4*letter 4]
def tails : List RP := [tail0,tail1,tail2,tail3,tail4,tail5,tail6,tail7,tail8,tail9,tail10,tail11,tail12,tail13,tail14]

def rhs (i : ℕ) := clock (bound.getD i 0)*initial.getD i nul+
  clock (bound.getD i 0+1)*Expr.lit (tails.getD i [])
def valid (i : ℕ) := Expr.agrees 6 (program.getD i nul) (rhs i)
theorem check0 : valid 0=true := by decide +kernel
theorem check1 : valid 1=true := by decide +kernel
theorem check2 : valid 2=true := by decide +kernel
theorem check3 : valid 3=true := by decide +kernel
theorem check4 : valid 4=true := by decide +kernel
theorem check5 : valid 5=true := by decide +kernel
theorem check6 : valid 6=true := by decide +kernel
theorem check7 : valid 7=true := by decide +kernel
theorem check8 : valid 8=true := by decide +kernel
theorem check9 : valid 9=true := by decide +kernel
theorem check10 : valid 10=true := by decide +kernel
theorem check11 : valid 11=true := by decide +kernel
theorem check12 : valid 12=true := by decide +kernel
theorem check13 : valid 13=true := by decide +kernel
theorem check14 : valid 14=true := by decide +kernel
theorem valid_all (i : Fin 15) : valid i.val=true := by
  fin_cases i
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  exact check14
#print axioms head6
#print axioms head5
#print axioms valid_all
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Fifth.Calc
