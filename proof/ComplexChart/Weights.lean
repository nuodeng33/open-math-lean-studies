module

public import ComplexChart.Specialize
public import Extensions.Neighborhood

/-! The manuscript's 34-weight slice and the three centered 35-weight charts. -/
@[expose] public section
namespace MultiplicationBudget.ComplexChart
open Filter Topology Polynomial MultiplicationBudget.Rank32 MultiplicationBudget.Chart
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000

def affineWeights {n : ℕ} (center : Fin n → ℕ) (cols : Fin 33 → Fin n) (i : Fin n) : Coeff :=
  (center i : Coeff) + ∑ j : Fin 33, if i = cols j then MvPolynomial.X j else 0

theorem eval_variables {n : ℕ} (center : Fin n → ℕ) (cols : Fin 33 → Fin n)
    (x : Vec) (i : Fin n) :
    MvPolynomial.eval x (affineWeights center cols i) =
      (center i : ℂ) + ∑ j : Fin 33, if i = cols j then x j else 0 := by
  simp only [affineWeights,map_add,map_natCast,map_sum,apply_ite,MvPolynomial.eval_X,map_zero]

lemma lift_variables {n : ℕ} (center : Fin n → ℕ) (cols : Fin 33 → Fin n)
    (v : R33) (i : Fin n) :
    MvPolynomial.eval (embed v) (affineWeights center cols i) =
      (((center i : ℝ) + (∑ j : Fin 33, if i = cols j then
        (ContinuousLinearMap.proj j : R33 →L[ℝ] ℝ) else 0) v : ℝ) : ℂ) := by
  rw [eval_variables,Complex.ofReal_add,Complex.ofReal_natCast,sum_apply,Complex.ofReal_sum]
  refine congrArg ((center i:ℂ) + ·) (Finset.sum_congr rfl fun j _ => ?_)
  by_cases h : i = cols j <;> simp [h,embed]

def weights35 := affineWeights origin chosen

def weights34 := affineWeights point active

def expanded := embed34 weights34

theorem all_open (s : Shape) : ContainsPrincipal (exactImage s weights35) := by
  apply cover_real _ _ (coordinates s 0)
  filter_upwards [all_coefficient_images_open s] with w hw
  obtain ⟨v,rfl⟩ := hw
  exact ⟨embed v,real_specialize s weights35 (weights v) _ (lift_variables origin chosen v)⟩

theorem all_dense (s : Shape) : Dense (exactImage s weights35) := (all_open s).dense

theorem fixed29 (x : Vec) : points weights34 x 29 = 5 := by
  rw [points,weights34,eval_variables,show point 29 = 5 by decide +kernel]
  have hh : ∀ j, 29 ≠ active j := by decide +kernel
  simp [hh]

lemma embed_eval (x : Vec) :
    points expanded x = embed34 (points weights34 x) := by
  funext i
  fin_cases i <;> rfl

theorem expanded_real (v : R33) (i : Fin 35) :
    MvPolynomial.eval (embed v) (expanded i) = ((embed34 (param34 v) i : ℝ) : ℂ) := by
  have h : points weights34 (embed v) = fun j => (param34 v j : ℂ) :=
    _root_.funext (lift_variables point active v)
  change points expanded (embed v) i = _
  rw [embed_eval,h]
  fin_cases i <;> rfl

theorem manuscript_open : ContainsPrincipal (exactImage .product20 expanded) := by
  apply cover_real _ _ (coeff34 0)
  filter_upwards [coefficients34_interior] with w hw
  obtain ⟨v,rfl⟩ := hw
  exact ⟨embed v,real_specialize .product20 expanded (embed34 (param34 v)) _ (expanded_real v)⟩

theorem manuscript_dense : Dense (exactImage .product20 expanded) := manuscript_open.dense

theorem complex_density : Dense sameDegree := manuscript_dense.mono (exact_subset _ _)

end
end MultiplicationBudget.ComplexChart
