import FirstSlice019
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Each of the six remainders in t is linear. In the polynomial
coefficient ring the first three remainder pairs are multiplied by D³
and the last three by D⁶. The tests below are honest polynomials in
one variable over K. No division by a potentially zero polynomial
occurs when building them. -/
namespace MultiplicationBudget.BReflection.TransferWide.System019.Cut.Slice
noncomputable section
open scoped Polynomial
set_option maxHeartbeats 4300000
set_option maxRecDepth 31000

abbrev Slot := Fin 3 ⊕ Fin 3
abbrev TestIndex := (Slot × Slot) ⊕ Slot
variable {K : Type} [Field K] (a : Slice K)

def W := a.den^3
def qw : Fin 3 → K[X] := ![Polynomial.C a.f,a.v,a.den]
def cw (i : Fin 3) : K[X] := Polynomial.C (weightC i)

def lq (i : Fin 3) := a.quad i 1-a.quad i 0+a.W*a.qw i
def sq (i : Fin 3) := 16*(a.cube i 1+a.cube i (-1)-2*a.cube i 0)
def lc (i : Fin 3) := a.cube i 1-a.cube i 0-a.sq i-a.W*cw i

def pivotA := a.lq 2
def pivotB := a.quad 2 0

def vector : Slot → K[X] × K[X]
  | .inl i =>
    (a.den*a.lq i-a.qw i*a.pivotA,a.den*a.quad i 0-a.qw i*a.pivotB)
  | .inr i =>
    (a.W*a.den^2*a.lc i+a.den*a.sq i*a.pivotA+
        cw i*(a.pivotA^2+a.W*a.den*a.pivotB),
     a.W*a.den^2*a.cube i 0+a.den*a.sq i*a.pivotB+cw i*a.pivotA*a.pivotB)

def testPoly : TestIndex → K[X]
  | .inl (i,j) =>
      (a.vector i).1*(a.vector j).2-(a.vector i).2*(a.vector j).1
  | .inr i =>
      a.W*a.den*(a.vector i).2^2 -
        (-a.pivotA*(a.vector i).2*(a.vector i).1+a.pivotB*(a.vector i).1^2)

def q (z : ℕ → K) (i : Fin 3) := qLine z (z 9) (slope z) i
def c (z : ℕ → K) (i : Fin 3) := cLine z (z 9) (slope z) i
def lin (z : ℕ → K) := linearQ (q z 2) (D z)
def con (z : ℕ → K) := q z 2 0
def rems (z : ℕ → K) := remainders z (z 9) (slope z) (D z) (lin z) (con z)
def factor (d : K) : Slot → K
  | .inl _ => d^3
  | .inr _ => (d^3)^2

theorem factor_ne {d : K} (hd : d≠0) (i : Slot) : factor d i≠0 := by
  cases i with
  | inl _ => exact pow_ne_zero 3 hd
  | inr _ => exact pow_ne_zero 2 (pow_ne_zero 3 hd)

theorem eval_W (y : K) : ev y a.W=D (a.point y)^3 := by
  rw [W,map_pow,eval_den]

theorem eval_qw (y : K) (i : Fin 3) :
    ev y (a.qw i)=weightQ (a.point y) i := by
  fin_cases i
  · exact ev_const y a.f
  · rfl
  · exact a.eval_den y

theorem eval_cw (y : K) (i : Fin 3) : ev y (cw i)=weightC i := ev_const _ _

theorem eval_lq (y : K) (hd : D (a.point y) ≠ 0) (i : Fin 3) :
    ev y (a.lq i)=D (a.point y)^3*linearQ (q (a.point y) i) (weightQ (a.point y) i) := by
  rw [lq,map_add,map_sub,map_mul,a.eval_quad y hd,a.eval_quad y hd,eval_W,eval_qw]
  unfold q linearQ
  ring

theorem eval_sq (y : K) (hd : D (a.point y) ≠ 0) (i : Fin 3) :
    ev y (a.sq i)=D (a.point y)^3*squareC (c (a.point y) i) := by
  simp only [sq,map_mul,map_ofNat,map_add,map_sub,a.eval_cube y hd,c,squareC]
  ring

theorem eval_lc (y : K) (hd : D (a.point y) ≠ 0) (i : Fin 3) :
    ev y (a.lc i)=D (a.point y)^3*linearC (c (a.point y) i) (weightC i) := by
  simp only [lc,map_mul,map_sub,a.eval_sq y hd,eval_W,eval_cw,a.eval_cube y hd,c,linearC]
  ring

theorem eval_pivotA (y : K) (hd : D (a.point y) ≠ 0) :
    ev y a.pivotA=D (a.point y)^3*lin (a.point y) := a.eval_lq y hd 2

theorem eval_pivotB (y : K) (hd : D (a.point y) ≠ 0) :
    ev y a.pivotB=D (a.point y)^3*con (a.point y) := a.eval_quad y hd 2 0

theorem eval_vector (y : K) (hd : D (a.point y) ≠ 0) (i : Slot) :
    ev y (a.vector i).1=factor (D (a.point y)) i*(rems (a.point y) i).1 ∧
    ev y (a.vector i).2=factor (D (a.point y)) i*(rems (a.point y) i).2 := by
  cases i with
  | inl i =>
    let z := a.point y
    change _ = D z^3*(pairQ (D z) (lin z) (con z) (q z i) (weightQ z i)).1 ∧
      _ = D z^3*(pairQ (D z) (lin z) (con z) (q z i) (weightQ z i)).2
    simp only [vector,map_sub,map_mul,eval_den,eval_qw,a.eval_lq y hd,a.eval_pivotA y hd,
      a.eval_pivotB y hd,a.eval_quad y hd,pairQ,z,q]
    constructor <;> ring
  | inr i =>
    let z := a.point y
    change _ = (D z^3)^2*(pairC (D z) (lin z) (con z) (c z i) (weightC i)).1 ∧
      _ = (D z^3)^2*(pairC (D z) (lin z) (con z) (c z i) (weightC i)).2
    simp only [vector,map_add,map_mul,map_pow,eval_W,eval_den,eval_cw,a.eval_lc y hd,
      a.eval_sq y hd,a.eval_pivotA y hd,a.eval_pivotB y hd,a.eval_cube y hd,pairC,z,c]
    constructor <;> ring

theorem pair_check (y : K) (hd : D (a.point y) ≠ 0) (i j : Slot) :
    ev y (a.testPoly (.inl (i,j)))=0 ↔
      (rems (a.point y) i).1*(rems (a.point y) j).2 =
      (rems (a.point y) i).2*(rems (a.point y) j).1 := by
  let z := a.point y
  have he : ev y (a.testPoly (.inl (i,j)))=factor (D z) i*factor (D z) j*
      ((rems z i).1*(rems z j).2-(rems z i).2*(rems z j).1) := by
    rw [testPoly,map_sub,map_mul,map_mul,(a.eval_vector y hd i).1,(a.eval_vector y hd i).2,
      (a.eval_vector y hd j).1,(a.eval_vector y hd j).2]
    unfold z
    ring
  rw [he,mul_eq_zero,or_iff_right (mul_ne_zero (factor_ne hd i) (factor_ne hd j)),sub_eq_zero]

theorem resultant_check (y : K) (hd : D (a.point y) ≠ 0) (i : Slot) :
    ev y (a.testPoly (.inr i))=0 ↔
      D (a.point y)*(rems (a.point y) i).2^2 =
      -lin (a.point y)*(rems (a.point y) i).2*(rems (a.point y) i).1+
        con (a.point y)*(rems (a.point y) i).1^2 := by
  let z := a.point y
  have he : ev y (a.testPoly (.inr i))=D z^3*(factor (D z) i)^2*
      (D z*(rems z i).2^2-(-lin z*(rems z i).2*(rems z i).1+con z*(rems z i).1^2)) := by
    simp only [testPoly,map_sub,map_mul,map_pow,map_add,map_neg,eval_W,eval_den,
      (a.eval_vector y hd i).1,(a.eval_vector y hd i).2,a.eval_pivotA y hd,
      a.eval_pivotB y hd,z]
    ring
  rw [he,mul_eq_zero,or_iff_right
    (mul_ne_zero (pow_ne_zero 3 hd) (pow_ne_zero 2 (factor_ne hd i))),sub_eq_zero]

theorem test_zero_iff (y : K) (hd : D (a.point y) ≠ 0) :
    (∀ i, ev y (a.testPoly i)=0) ↔
    minors (D (a.point y)) (lin (a.point y)) (con (a.point y)) (rems (a.point y)) := by
  constructor
  · intro h
    exact ⟨fun i j => (a.pair_check y hd i j).mp (h (.inl (i,j))),
      fun i => (a.resultant_check y hd i).mp (h (.inr i))⟩
  · rintro ⟨h,h'⟩ (⟨i,j⟩|i)
    · exact (a.pair_check y hd i j).mpr (h i j)
    · exact (a.resultant_check y hd i).mpr (h' i)

theorem checked_iff [CharP K 31] [IsAlgClosed K] (y : K) (hd : D (a.point y) ≠ 0) :
    checked (a.point y) (a.point y 9) (slope (a.point y)) 2 ↔
      ∀ i, ev y (a.testPoly i)=0 := by
  let z := a.point y
  change Test (D z) (lin z) (con z) (rems z) ↔ _
  rw [a.test_zero_iff y hd,minors_iff _ _ _ hd]
  exact ⟨And.left,fun h => ⟨h,fun _ => IsAlgClosed.exists_pow_nat_eq _ (by decide)⟩⟩

#print axioms eval_vector
#print axioms pair_check
#print axioms resultant_check
#print axioms test_zero_iff
#print axioms checked_iff
end
end MultiplicationBudget.BReflection.TransferWide.System019.Cut.Slice
