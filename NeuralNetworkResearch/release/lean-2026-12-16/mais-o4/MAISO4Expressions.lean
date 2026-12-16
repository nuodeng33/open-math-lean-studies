import MAISRealQuantifierElimination

/-! # Piecewise-rational expressions and polynomial-sign predicates
A concrete program for every formula. All final tests are on polynomials
over the rationals in the free variables. No real-valued oracle constants. -/
open scoped BigOperators Classical Topology
open MAIS.PolynomialBranches MAIS.RealQuantifierElimination
namespace MAIS.O4.Select
noncomputable section
variable {ι : Type} {m n : ℕ}

open SignType

structure E (ι : Type) where
  code : SignTree ι (Expr ι)

namespace E

def val (x : ι → ℝ) (a : E ι) := Expr.eval x (a.code.run x)

def var (i : ι) : E ι := ⟨.leaf (.polynomial (.X i))⟩

def nat (n : ℕ) : E ι := ⟨.leaf (.polynomial (n : MvPolynomial ι ℚ))⟩

instance : Zero (E ι) := ⟨nat 0⟩
instance : One (E ι) := ⟨nat 1⟩

def binary (a b : E ι) (f : Expr ι → Expr ι → Expr ι) : E ι :=
  ⟨a.code.bind fun c => b.code.bind fun d => .leaf (f c d)⟩

instance : Add (E ι) := ⟨fun a b => binary a b (· + ·)⟩
instance : Sub (E ι) := ⟨fun a b => binary a b (· - ·)⟩
instance : Mul (E ι) := ⟨fun a b => binary a b (· * ·)⟩
instance : Div (E ι) := ⟨fun a b => binary a b (· / ·)⟩

def power (a : E ι) : ℕ → E ι
  | 0 => 1
  | n+1 => power a n * a

def plusPart (a : E ι) : E ι :=
  ⟨a.code.bind fun z => z.signTree.bind fun s => .leaf (if s = 1 then z else 0)⟩

def ifZero (a b c : E ι) : E ι :=
  ⟨a.code.bind fun z => z.signTree.bind fun s => if s = 0 then b.code else c.code⟩

def total : {n : ℕ} → (Fin n → E ι) → E ι
  | 0, _ => 0
  | _+1, f => f 0 + total (fun i => f i.succ)

def isSign (a : E ι) (s : SignType) : Formula ι :=
  .ofSignTree <| a.code.bind fun z => z.signTree.bind fun t => .leaf (t == s)

def eq (a b : E ι) := (a-b).isSign 0
def le (a b : E ι) := Formula.not ((a-b).isSign 1)
def lt (a b : E ι) := (b-a).isSign 1

variable (x : ι → ℝ) (a b c : E ι)

@[simp] theorem val_var (i : ι) : val x (var i) = x i := by simp [val,var,Expr.eval]
@[simp] theorem val_nat (k : ℕ) : val x (nat k) = k := by simp [val,nat,Expr.eval]
@[simp] theorem val_zero : val x 0 = 0 := by change val x (nat 0) = 0; simp
@[simp] theorem val_one : val x 1 = 1 := by change val x (nat 1) = 1; simp

@[simp] theorem val_add : val x (a + b) = val x a + val x b := by
  change val x (binary a b (· + ·)) = _
  simp [val,binary]

@[simp] theorem val_sub : val x (a - b) = val x a - val x b := by
  change val x (binary a b (· - ·)) = _
  simp [val,binary]

@[simp] theorem val_mul : val x (a * b) = val x a * val x b := by
  change val x (binary a b (· * ·)) = _
  simp [val,binary]

@[simp] theorem val_div : val x (a / b) = val x a / val x b := by
  change val x (binary a b (· / ·)) = _
  simp [val,binary]

@[simp] theorem val_power (k : ℕ) : val x (a.power k) = val x a ^ k := by
  induction k with
  | zero => simp [power]
  | succ k ih => rw [power,val_mul,ih,pow_succ]

@[simp] theorem val_plusPart : val x a.plusPart = max 0 (val x a) := by
  unfold plusPart val
  simp only [SignTree.run_bind,Expr.run_signTree,SignTree.run_leaf]
  split_ifs with h
  · exact (max_eq_right (sign_eq_one_iff.mp h).le).symm
  · rw [Expr.eval_zero,max_eq_left (not_lt.mp (mt sign_eq_one_iff.mpr h))]

@[simp] theorem val_ifZero : val x (a.ifZero b c) = if val x a = 0 then val x b else val x c := by
  unfold ifZero val
  simp only [SignTree.run_bind,Expr.run_signTree,sign_eq_zero_iff]
  split_ifs <;> rfl

@[simp] theorem val_total (f : Fin n → E ι) : val x (total f) = ∑ i, val x (f i) := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,val_add,ih,Fin.sum_univ_succ]

@[simp] theorem isSign_iff (s : SignType) :
    (a.isSign s).Holds x ↔ sign (val x a) = s := by simp [isSign,val]

@[simp] theorem eq_iff : (a.eq b).Holds x ↔ val x a = val x b := by
  simp [eq,sign_eq_zero_iff,sub_eq_zero]

@[simp] theorem le_iff : (a.le b).Holds x ↔ val x a ≤ val x b := by
  rw [le,Formula.Holds,isSign_iff,val_sub,sign_eq_one_iff,sub_pos,not_lt]

@[simp] theorem lt_iff : (a.lt b).Holds x ↔ val x a < val x b := by
  rw [lt,isSign_iff,val_sub,sign_eq_one_iff,sub_pos]

end E
#print axioms E.val_plusPart
#print axioms E.le_iff

end
end MAIS.O4.Select
