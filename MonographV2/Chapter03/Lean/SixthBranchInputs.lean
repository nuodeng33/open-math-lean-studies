import SixthBranchExpressions
import SixthBranchQuadratic

/-! The literal variables are Z, followed by the same 42 slots as the
two initial systems, with slot 4 interpreted as the square root and
slot 20 unused. Label 29 has already been divided by itself. -/
namespace MF25.ReflectionSixthPacket.Source.Calc
open RatJet MultiplicationBudget MultiplicationBudget.BRowBridge Lift Polynomial
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000

def labelIndex (j : ℕ) :=
  match j with
  | 30 => 10
  | 29 => 20
  | 28 => 12
  | 27 => 11
  | 26 => 15
  | 25 => 14
  | 24 => 16
  | 23 => 17
  | 22 => 18
  | 21 => 19
  | _ => j+21

def letter (j d : ℕ) : Expr := .lit (atom j d)
def root : Expr := letter 4 2
def zero : Expr := .lit []

def point (b : Bool) (j : Fin 11) : Expr :=
  let d := if b then 4 else 1
  match j.val with
  | 0 => if b then num (3/8)*letter 10 1+letter 0 d else letter 0 d
  | 1 => letter 1 d
  | 2 => letter 2 2
  | 3 => letter 3 2
  | 4 => root*root
  | 5 => letter 5 d
  | 6 => if b then num (1/16)*letter 10 1+letter 6 d else letter 6 d
  | 7 => letter 7 d
  | 8 => letter 8 3
  | 9 => letter 9 2
  | _ => letter 13 (if b then 7 else 1)

def targetTerm (b : Bool) (i : ℕ) : Expr :=
  if i%2=0 then letter (labelIndex i) ((32-i)/2)
  else root*point b 10*(if i=29 then num 1 else letter (labelIndex i) ((29-i)/2))

def matchesTarget (b : Bool) (n : ℕ) (Y : ArrayP) : Bool :=
  (List.range 31).all fun i => Expr.agrees n (slot Y i) (targetTerm b i)

variable {A : Type} [CommRing A] [Algebra ℚ A]
noncomputable section

def coord (b : Bool) (x : ℕ → A) : Column A := fun j => (point b j).read x

def m (x : ℕ → A) : NormalB.Labels A := fun j =>
  if j.val=29 then 1 else x (labelIndex j.val+1)

def frame (b : Bool) (x : ℕ → A) := inputs (coord b x) (root.read x)

def actual (b : Bool) (x : ℕ → A) := generic (m x) (coord b x) (x 0) (root.read x)

theorem letter_read (x : ℕ → A) {j d : ℕ} (hj : j<42) (hd : d<64) :
    (letter j d).read x=x 0^d*x (j+1) := value_atom _ hj hd

theorem root_read (x : ℕ → A) : root.read x=x 0^2*x 5 :=
  letter_read x (by decide : 4<42) (by decide)

theorem target_read (b : Bool) (x : ℕ → A) (j : Fin 31) :
    (targetTerm b j.val).read x=labels (m x) (x 0) (root.read x) (coord b x 10) j := by
  have id : labelIndex j.val<42 := by fin_cases j <;> decide
  rw [targetTerm,labels,m]
  by_cases he : j.val%2=0
  · rw [ite_eq_left he,ite_eq_left he,ite_eq_right (by omega : j.val≠29),
      letter_read x id (by omega)]
  rw [ite_eq_right he,ite_eq_right he,Expr.read_mul,Expr.read_mul]
  change root.read x*coord b x 10*_ = _
  by_cases h : j.val=29
  · rw [ite_eq_left h,ite_eq_left h,num_read,map_one,h]
    simp
  rw [ite_eq_right h,ite_eq_right h,letter_read x id (by omega),←mul_assoc]

variable [Nontrivial A]

theorem target_eq (b : Bool) (x : ℕ → A) {n : ℕ} (hn : x 0^(n+1)=0) {Y : ArrayP}
    (ht : top Y 32) (hy : matchesTarget b n Y=true) :
    poly x Y=NormalB.target (labels (m x) (x 0) (root.read x) (coord b x 10)) := by
  rw [←NormalB.centered_series (centered x (by decide) ht)]
  apply congrArg NormalB.target
  funext j
  have he := Expr.eq_of_agrees x hn (List.all_eq_true.mp hy j.val (List.mem_range.mpr j.isLt))
  rw [slot_read,target_read] at he
  exact he

#print axioms letter_read
#print axioms root_read
#print axioms target_read
#print axioms target_eq
end
end MF25.ReflectionSixthPacket.Source.Calc
