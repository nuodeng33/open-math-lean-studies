module

public import SignCompetition.Seed
public import SignBudget.OptimalProgram

/-!
Recover the four-gate coordinates from the output. The triangular
square-root computation is the one already used by MF-01. No inverse
of a chosen list of intermediate registers is assumed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Polynomial SignBudget

namespace SignCompetition.Four
namespace Coordinates

abbrev Vec := ℕ → ℝ

def expansion (h : Top) (r : Low) (α v w z : ℝ) : Vec :=
  let c := α + h 6*h 5/2
  fun
  | 0 => h 0 ^ 2 + r 0
  | 1 => 2*h 0*h 1 + r 1
  | 2 => 2*h 0*h 2 + h 1^2 + r 2
  | 3 => 2*h 0*c + 2*h 1*h 2 + z + (h 6*w + h 5*v)/2
  | 4 => 2*h 0*h 4 + 2*h 1*c + h 2^2 + r 4
  | 5 => 2*h 0*h 5 + 2*h 1*h 4 + 2*h 2*c + w
  | 6 => 2*h 0*h 6 + 2*h 1*h 5 + 2*h 2*h 4 + c^2 + v
  | 7 => 2*h 1*h 6 + 2*h 2*h 5 + 2*c*h 4
  | 8 => 2*h 0 + 2*h 6*h 2 + 2*h 5*c + h 4^2
  | 9 => 2*h 1 + 2*h 6*c + 2*h 5*h 4
  | 10 => 2*h 2 + 2*h 6*h 4 + h 5^2
  | 11 => 2*c + 2*h 6*h 5
  | 12 => 2*h 4 + h 6^2
  | 13 => 2*h 5
  | 14 => 2*h 6
  | 15 => 0
  | 16 => 1
  | _ => 0

theorem expansion_eval (h : Top) (r : Low) (α v w z x : ℝ) :
    ∑ j ∈ Finset.range 17, expansion h r α v w z j * x^j = shape h r α v w z x := by
  norm_num [expansion, Finset.sum_range_succ, shape, high, low]
  ring

def poly (b : Vec) : Poly := ∑ j ∈ Finset.range 17, C (b j) * X^j

theorem coeff_poly (b : Vec) {j : ℕ} (hj : j < 17) :
    (poly b).coeff j = b j := by
  simp [poly, hj]

theorem poly_bound (b : Vec) : (poly b).natDegree ≤ 16 := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_X_pow]
  exact Nat.le_of_lt_succ (Finset.mem_range.mp hj)

theorem translate {p : Poly} {l a : ℝ} {h : Top} {r : Low} {α v w z : ℝ}
    (he : ∀ x : ℝ, p.eval x = l * shape h r α v w z (x+a)) :
    p = C l * taylor a (poly (expansion h r α v w z)) := by
  apply Polynomial.funext
  intro x
  rw [he, eval_mul, eval_C, taylor_eval, ← expansion_eval]
  simp only [poly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]

theorem top_pair {p : Poly} {l a : ℝ} {h : Top} {r : Low} {α v w z : ℝ}
    (he : ∀ x : ℝ, p.eval x = l * shape h r α v w z (x+a)) :
    p.coeff 16 = l ∧ p.coeff 15 = 16 * l * a := by
  let b := expansion h r α v w z
  have h₁ : (hasseDeriv 16 (poly b)).natDegree < 1 :=
    (natDegree_hasseDeriv_le _ _).trans_lt (by have := poly_bound b; omega)
  have h₂ : (hasseDeriv 15 (poly b)).natDegree < 2 :=
    (natDegree_hasseDeriv_le _ _).trans_lt (by have := poly_bound b; omega)
  have h16 : (poly b).coeff 16 = 1 := (coeff_poly b (by decide : 16 < 17)).trans rfl
  have h15 : (poly b).coeff 15 = 0 := (coeff_poly b (by decide : 15 < 17)).trans rfl
  rw [translate he, coeff_C_mul, coeff_C_mul, taylor_coeff, taylor_coeff]
  change l * (hasseDeriv 16 (poly b)).eval a = _ ∧ l * (hasseDeriv 15 (poly b)).eval a = _
  rw [eval_eq_sum_range' h₁, eval_eq_sum_range' h₂]
  norm_num [Finset.sum_range_succ, hasseDeriv_coeff, h16, h15, show Nat.choose 16 15 = 16 by decide]
  ring

open SignBudget.Four

def topOf (b : Vec) : Top := ![m0 b, m1 b, m2 b, 0, m4 b, m5 b, m6 b]
def lowOf (b : Vec) : Low := ![error0 b 0, error1 b 0, error2 b 0, 0, error4 b 0]
def alpha (b : Vec) := m3 b - m6 b * m5 b / 2
def V (b : Vec) := error6 b 0
def W (b : Vec) := error5 b 0
def Z (b : Vec) := error3 b 0 - (m6 b * W b + m5 b * V b) / 2

@[fun_prop] theorem continuous_topOf : Continuous topOf := by
  apply continuous_pi
  intro i
  fin_cases i <;> norm_num [topOf] <;> fun_prop

@[fun_prop] theorem continuous_lowOf : Continuous lowOf := by
  apply continuous_pi
  intro i
  fin_cases i <;> norm_num [lowOf, error0, error1, error2, error4] <;> fun_prop

@[fun_prop] theorem continuous_alpha : Continuous alpha := by unfold alpha; fun_prop
@[fun_prop] theorem continuous_V : Continuous V := by unfold V error6; fun_prop
@[fun_prop] theorem continuous_W : Continuous W := by unfold W error5; fun_prop
@[fun_prop] theorem continuous_Z : Continuous Z := by unfold Z error3; fun_prop

def trimTop (h : Top) : Top := ![h 0,h 1,h 2,0,h 4,h 5,h 6]
def trimLow (r : Low) : Low := ![r 0,r 1,r 2,0,r 4]

theorem decode (h : Top) (r : Low) (α v w z : ℝ) :
    let b := expansion h r α v w z
    topOf b = trimTop h ∧ lowOf b = trimLow r ∧
    alpha b = α ∧ V b = v ∧ W b = w ∧ Z b = z := by
  intro b
  have d7 : m7 b = 0 := by simp [m7, b, expansion]
  have d6 : m6 b = h 6 := by rw [m6, d7]; simp only [b, expansion]; ring
  have d5 : m5 b = h 5 := by rw [m5, d7]; simp only [b, expansion]; ring
  have d4 : m4 b = h 4 := by rw [m4, d7, d6]; simp only [b, expansion]; ring
  have d3 : m3 b = α + h 6 * h 5 / 2 := by
    rw [m3, d7, d6, d5]; simp only [b, expansion]; ring
  have d2 : m2 b = h 2 := by rw [m2, d7, d6, d5, d4]; simp only [b, expansion]; ring
  have d1 : m1 b = h 1 := by rw [m1, d7, d6, d5, d4, d3]; simp only [b, expansion]; ring
  have d0 : m0 b = h 0 := by rw [m0, d7, d6, d5, d4, d3, d2]; simp only [b, expansion]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [topOf, trimTop, d0, d1, d2, d4, d5, d6]
  · funext i
    fin_cases i <;> norm_num [lowOf, trimLow, error0, error1, error2, error4,
      d0, d1, d2, d3, d4] <;> simp only [b, expansion] <;> ring
  all_goals
    simp only [alpha, Z, V, W, error3, error5, error6, d0, d1, d2, d3, d4, d5, d6]
    try simp only [b, expansion]
    ring

theorem seed_trim (l a : ℝ) (h : Top) (r : Low) (α e F G : ℝ) :
    seed l a (trimTop h) (trimLow r) α e F G = seed l a h r α e F G := by
  rfl

end Coordinates
end SignCompetition.Four
