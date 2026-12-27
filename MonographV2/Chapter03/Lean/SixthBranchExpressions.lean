import SixthBranchConvolution

/-! A certificate may compare two scalar expressions at a lower order
than that used by the monic quotients. The evaluator checks the bound
on every product before the comparison. -/
namespace MF25.ReflectionSixthPacket.Source.Calc
open RatJet Polynomial
set_option maxHeartbeats 1300000
set_option maxRecDepth 28000

inductive Expr where
  | lit (p : RP)
  | add (p q : Expr)
  | sub (p q : Expr)
  | mul (p q : Expr)

instance : Add Expr := ⟨Expr.add⟩
instance : Sub Expr := ⟨Expr.sub⟩
instance : Mul Expr := ⟨Expr.mul⟩

namespace Expr

def run (n : ℕ) : Expr → RP
  | .lit p => trim n p
  | .add p q => mergeRat (p.run n) (q.run n)
  | .sub p q => mergeRat (p.run n) (negRat (q.run n))
  | .mul p q => Calc.mul n (p.run n) (q.run n)

def ok (n : ℕ) : Expr → Bool
  | .lit _ => true
  | .add p q | .sub p q => p.ok n && q.ok n
  | .mul p q => p.ok n && q.ok n && profile (p.run n) && profile (q.run n)

def agrees (n : ℕ) (p q : Expr) : Bool :=
  p.ok n && q.ok n && decide (p.run n=q.run n)

variable {A : Type} [CommRing A] [Algebra ℚ A]

def read (x : ℕ → A) : Expr → A
  | .lit p => value x p
  | .add p q => p.read x+q.read x
  | .sub p q => p.read x-q.read x
  | .mul p q => p.read x*q.read x

theorem correct (x : ℕ → A) {n : ℕ} (h : x 0^(n+1)=0) :
    ∀ p : Expr, p.ok n=true → value x (p.run n)=p.read x
  | .lit _, _ => value_trim x h _
  | .add p q, a => by
    rw [ok,Bool.and_eq_true] at a
    rw [run,value_add,correct x h p a.1,correct x h q a.2,read]
  | .sub p q, a => by
    rw [ok,Bool.and_eq_true] at a
    rw [run,value_add,value_neg,correct x h p a.1,correct x h q a.2,read,sub_eq_add_neg]
  | .mul p q, a => by
    simp only [ok,Bool.and_eq_true] at a
    rw [run,value_mul x h _ _ a.1.2 a.2,correct x h p a.1.1.1,correct x h q a.1.1.2,read]

theorem eq_of_agrees (x : ℕ → A) {n : ℕ} (h : x 0^(n+1)=0)
    {p q : Expr} (he : agrees n p q=true) : p.read x=q.read x := by
  simp only [agrees,Bool.and_eq_true,decide_eq_true_eq] at he
  rw [←correct x h p he.1.1,←correct x h q he.1.2,he.2]

@[simp] theorem read_add (x : ℕ → A) (p q : Expr) : (p+q).read x=p.read x+q.read x := rfl
@[simp] theorem read_sub (x : ℕ → A) (p q : Expr) : (p-q).read x=p.read x-q.read x := rfl
@[simp] theorem read_mul (x : ℕ → A) (p q : Expr) : (p*q).read x=p.read x*q.read x := rfl

end Expr

def slot (p : ArrayP) (i : ℕ) := Expr.lit (p.getD i [])
def num (c : ℚ) := Expr.lit (const c)

variable {A : Type} [CommRing A] [Algebra ℚ A]

theorem slot_read (x : ℕ → A) (p : ArrayP) (i : ℕ) :
    (slot p i).read x=(poly x p).coeff i := (coeff x p i).symm

theorem num_read (x : ℕ → A) (c : ℚ) :
    (num c).read x=algebraMap ℚ A c := value_const _ _

def product (n : ℕ) (q h : ArrayP) : ArrayP :=
  (List.range (q.length+h.length)).map (prod n q h)

theorem at_range (x : ℕ → A) (f : ℕ → RP) {b i : ℕ} (hi : i<b) :
    (poly x ((List.range b).map f)).coeff i=value x (f i) := by
  rw [coeff,List.getD_eq_getElem _ _ (by simp [hi]),List.getElem_map,List.getElem_range]

theorem product_eq (x : ℕ → A) {n : ℕ} (hn : x 0^(n+1)=0)
    {q h : ArrayP} (hq : bounded q=true) (hh : bounded h=true) :
    poly x (product n q h)=poly x q*poly x h := by
  ext i
  by_cases e : i<q.length+h.length
  · rw [product,at_range x _ e,value_prod x hn hq hh]
  rw [coeff,List.getD_eq_default _ _ (by simpa [product] using Nat.le_of_not_lt e),
      coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hz : value x []=0 := rfl
  rw [hz]
  symm
  apply Finset.sum_eq_zero
  intro j hj
  have hji := Finset.mem_range.mp hj
  rw [coeff,coeff]
  by_cases a : q.length≤j
  · rw [List.getD_eq_default _ _ a,hz,zero_mul]
  · rw [List.getD_eq_default _ _ (show h.length ≤ i-j by omega),hz,mul_zero]

#print axioms Expr.correct
#print axioms Expr.eq_of_agrees
#print axioms slot_read
#print axioms product_eq
end MF25.ReflectionSixthPacket.Source.Calc
