module

public import TiltDensity

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace
namespace Dictionary

variable {n m : ℕ} {v : ℝ≥0} {lam : ℝ} {μ : Measure (Ambient n)}


namespace Tilt
open Trials Metric

def truth : Dict E 2 := ![xray,yray]

def r : ℝ := Real.sqrt 3
theorem r2 : r^2 = 3 := Real.sq_sqrt (by norm_num)
theorem rlo : 1 < r := by
  have hr : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  nlinarith [r2]

theorem u_coordinates_exact_unit : (r/((2 : ℕ) : ℝ))^2 + (-1/((2 : ℕ) : ℝ))^2 = 1 := by nlinarith [r2]
def u := planar (r/((2 : ℕ) : ℝ)) (-1/((2 : ℕ) : ℝ)) u_coordinates_exact_unit
theorem w_coordinates_exact_unit : (-1/((2 : ℕ) : ℝ))^2 + (r/((2 : ℕ) : ℝ))^2 = 1 := by nlinarith [r2]
def w := planar (-1/((2 : ℕ) : ℝ)) (r/((2 : ℕ) : ℝ)) w_coordinates_exact_unit
def C : Dict E 2 := ![u,w]
def ua := planar (r/2) (1/2) (by nlinarith [r2])
def wa := planar (1/2) (r/2) (by nlinarith [r2])

def code (y : E) : Code 2 := ![2 * ⟪(ua:E),y⟫,2 * ⟪(wa:E),y⟫]

theorem feasible (i : Fin 2) {z : E} (hz : ‖z‖ ≤ 1/2) :
    0 ≤ code ((truth i:E)+z) := by
  have l (x : D) (h : 1/2 ≤ ⟪(x:E),(truth i:E)⟫) : 0 ≤ 2 * ⟪(x:E),(truth i:E)+z⟫ := by
    have hc := cs (x:E) (-z)
    rw [unit_norm,norm_neg,inner_neg_right] at hc
    rw [inner_add_right]
    linarith
  intro j
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · apply l ua
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;>
      norm_num [ua,truth,xray,yray,dot] <;> linarith [rlo]
  apply l wa
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;>
    norm_num [wa,truth,xray,yray,dot] <;> linarith [rlo]

theorem exact_fit (y : E) : fit C (code y) = y := by
  unfold fit
  rw [Fin.sum_univ_two]
  ext i
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;>
    norm_num [code,C,Algebraic.euclidean_product,Fin.sum_univ_two,u,w,ua,wa] <;>
    first | linear_combination (y 0 / 2)*r2 | linear_combination (y 1 / 2)*r2

theorem mass_bound (y : E) : mass (code y) ≤ 4*‖y‖ := by
  have h (x : D) : ⟪(x:E),y⟫ ≤ ‖y‖ := by simpa using cs (x:E) y
  rw [mass,Fin.sum_univ_two]
  change 2 * ⟪(ua:E),y⟫ + 2 * ⟪(wa:E),y⟫ ≤ _
  linarith [h ua,h wa]

theorem cmp_cost (hl : 0 < lam) (i : Fin 2) {z : E} (hz : ‖z‖ ≤ 1/2) :
    loss lam ((truth i:E)+z) C ≤ lam * 6 := by
  apply fits hl (feasible i hz) (exact_fit _)
  have hn := norm_add_le (truth i:E) z
  rw [unit_norm] at hn
  exact (mass_bound _).trans (by linarith)

#print axioms cmp_cost
end Tilt
end Dictionary
