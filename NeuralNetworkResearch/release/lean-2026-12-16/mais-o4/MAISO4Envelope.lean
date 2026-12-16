import MAISO4Rank
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # A differentiable upper contact for the ReLU objective
Stationarity is proved without differentiating a discontinuous derivative
under an integral. At a tie, the upper contact takes zero as slope. -/
open MeasureTheory Set
open scoped BigOperators Classical Topology
namespace MAIS.O4.Rank
noncomputable section

open SparseUniform O4FirstCap
variable {n m : ℕ} {S c : ℝ}



def score (W : Net n m) (b : X m) (i : Fin m) : X m → ℝ :=
  affineRow ((W.transpose * W) i) (b i)

def active (z x : ℝ) : ℝ := if 0 < z then z - x else 0

def residue (W : Net n m) (b : X m) (i : Fin m) (x : X m) :=
  active (score W b i x) (x i)

def C₂ (z x d e : ℝ) : ℝ := (z-x)^2 + (2*d^2 + e^2)
def C₄ (e : ℝ) : ℝ := 2*e^2

theorem contact {x : ℝ} (hx : 0 ≤ x) (w z : ℝ) :
    (x-relu w)^2 ≤ (x-relu z)^2 + 2 * active z x * (w-z) + (w-z)^2 := by
  unfold active relu
  rcases lt_or_ge 0 z with hz|hz
  · rw [if_pos hz,max_eq_right hz.le]
    rcases le_total 0 w with hw|hw
    · rw [max_eq_right hw]; exact le_of_eq (by ring)
    · rw [max_eq_left hw]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hx hw]
  · rw [if_neg (not_lt.mpr hz),max_eq_left hz]
    rcases le_total 0 w with hw|hw
    · rw [max_eq_right hw]
      nlinarith [mul_nonneg hx hw,mul_nonpos_of_nonneg_of_nonpos hw hz]
    · rw [max_eq_left hw]
      nlinarith [sq_nonneg (w-z)]

theorem majorant {x : ℝ} (hx : 0 ≤ x) (z d e t : ℝ) :
    (x - relu (z + t*d + t^2*e))^2 ≤
      (x - relu z)^2 + (2*t)*(active z x * d) + t^2*C₂ z x d e + t^4*C₄ e := by
  refine (contact hx _ z).trans ?_
  have hr : (active z x)^2 ≤ (z-x)^2 := by
    unfold active; split <;> simp [sq_nonneg]
  have h1 := mul_le_mul_of_nonneg_left hr (sq_nonneg t)
  unfold C₂ C₄
  nlinarith only [h1, sq_nonneg (t*(active z x-e)), sq_nonneg (t*d - t^2*e)]

theorem lin_zero {B D E : ℝ} (h : ∀ t : ℝ, 0 ≤ (2*t)*B + t^2*D + t^4*E) :
    B = 0 := by
  let f := fun t : ℝ => (2*t)*B + t^2*D + t^4*E
  have hm : IsLocalMin f 0 := Filter.Eventually.of_forall fun t => by
    change f 0 ≤ f t
    simpa [f] using h t
  have hid : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id' _
  have hf : HasDerivAt f (2*B) 0 := by
    simpa [f] using (((hid.const_mul 2).mul_const B).add ((hid.pow 2).mul_const D)).add
      ((hid.pow 4).mul_const E)
  linarith [hm.hasDerivAt_eq_zero hf]

theorem unrestricted (W : Net n m) : gramCap W 1 := by
  intro i j _
  simp only [Matrix.mul_apply, Matrix.transpose_apply, one_mul]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r => W r i) (fun r => W r j)
  have hi : 0 ≤ ∑ r, W r i * W r i := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  simp only [pow_two] at h
  rw [←Real.sqrt_mul hi]
  exact (Real.le_sqrt_of_sq_le (by rw [sq_abs,pow_two]; exact h))

theorem score_cont (W : Net n m) (b : X m) (i : Fin m) :
    Continuous (score W b i) := by unfold score affineRow; fun_prop

theorem residue_times (hS : 0 ≤ S) (hu : S ≤ 1)
    (W : Net n m) (b : X m) (i : Fin m) {d : X m → ℝ} (hd : Continuous d) :
    Integrable (fun x => residue W b i x * d x) (inputLaw m S) := by
  let A := {x | 0 < score W b i x}
  have hA : MeasurableSet A := (isOpen_lt continuous_const (score_cont W b i)).measurableSet
  have hi : Integrable (fun x => (score W b i x - x i) * d x) (inputLaw m S) :=
    input_integrable hS hu (((score_cont W b i).sub (continuous_apply i)).mul hd)
  convert hi.indicator hA using 1
  funext x
  simp [residue, active, Set.indicator, A,ite_mul]

theorem residue_integrable (hS : 0 ≤ S) (hu : S ≤ 1)
    (W : Net n m) (b : X m) (i : Fin m) : Integrable (residue W b i) (inputLaw m S) := by
  simpa using residue_times hS hu W b i (continuous_const (y := (1:ℝ)))

#print axioms majorant
#print axioms lin_zero
#print axioms unrestricted
#print axioms residue_times

end
end MAIS.O4.Rank
