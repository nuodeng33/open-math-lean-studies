module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! A binary form of degree d is encoded by its dehomogenization at x=1, including smaller affine degrees. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

variable {d e : ℕ} {P Q : ℝ[X]}

/-- The coefficient of X^j encodes x^(d-j)y^j. The vertical projective point is retained. -/
def Form (d : ℕ) (P : ℝ[X]) := P.natDegree ≤ d

theorem Form.coeff_zero (h : Form d P) {i : ℕ} (hi : d < i) : P.coeff i=0 :=
  coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h hi)

theorem Form.add (h : Form d P) (h' : Form d Q) : Form d (P+Q) :=
  (natDegree_add_le _ _).trans (max_le h h')

theorem Form.sub (h : Form d P) (h' : Form d Q) : Form d (P-Q) :=
  (natDegree_sub_le _ _).trans (max_le h h')

theorem Form.scale (h : Form d P) (t : ℝ) : Form d (t • P) :=
  (natDegree_smul_le _ _).trans h

theorem Form.mul (h : Form d P) (h' : Form e Q) : Form (d+e) (P*Q) :=
  natDegree_mul_le.trans (Nat.add_le_add h h')

theorem Form.pow (h : Form d P) (k : ℕ) : Form (k*d) (P^k) :=
  natDegree_pow_le.trans (Nat.mul_le_mul_left k h)

theorem Form.weaken (h : Form d P) (he : d≤e) : Form e P := le_trans h he

def hom (d : ℕ) (P : ℝ[X]) (x y : ℝ) :=
  ∑ j ∈ Finset.range (d+1), P.coeff j*x^(d-j)*y^j

theorem hom_scale (d : ℕ) (P : ℝ[X]) (c x y : ℝ) :
    hom d P (c*x) (c*y) = c^d*hom d P x y := by
  rw [hom,hom,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have h : j≤d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [mul_pow,mul_pow]
  calc
    _ = c^(d-j)*c^j*(P.coeff j*x^(d-j)*y^j) := by ring
    _ = _ := by rw [←pow_add,Nat.sub_add_cancel h]

theorem hom_affine (h : Form d P) {x : ℝ} (hx : x≠0) (y : ℝ) :
    hom d P x y=x^d*P.eval (y/x) := by
  rw [hom,eval_eq_sum_range' (Nat.lt_succ_of_le h),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have h' : j≤d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hp : x^(d-j)*x^j=x^d := by rw [←pow_add,Nat.sub_add_cancel h']
  rw [div_pow]
  field_simp
  linarith only [congrArg (fun a => a*P.coeff j*y^j) hp]

theorem hom_one (h : Form d P) (y : ℝ) : hom d P 1 y=P.eval y := by
  rw [hom_affine h one_ne_zero,one_pow,one_mul,div_one]

theorem hom_vertical (d : ℕ) (P : ℝ[X]) (y : ℝ) :
    hom d P 0 y=P.coeff d*y^d := by
  rw [hom,Finset.sum_eq_single d]
  · simp
  · intro j hj hn
    have h' := Finset.mem_range.mp hj
    rw [zero_pow (by omega : d-j≠0),mul_zero,zero_mul]
  · simp

theorem hom_mul (h : Form d P) (h' : Form e Q) (x y : ℝ) :
    hom (d+e) (P*Q) x y = hom d P x y * hom e Q x y := by
  by_cases hx : x=0
  · subst x
    rw [hom_vertical,hom_vertical,hom_vertical,coeff_mul_add_eq_of_natDegree_le h h',pow_add]
    ring
  rw [hom_affine (h.mul h') hx,hom_affine h hx,hom_affine h' hx,eval_mul,pow_add]
  ring

theorem form_ext (h : Form d P) (h' : Form d Q) (he : ∀ x y, hom d P x y=hom d Q x y) :
    P=Q := by
  apply P.eq_of_infinite_eval_eq Q
  refine Set.infinite_univ.mono (fun y _ => ?_)
  exact (hom_one h y).symm.trans ((he 1 y).trans (hom_one h' y))

end
end StructureCompetition.BinaryForms
