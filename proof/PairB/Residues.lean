module

public import PairB.Lift

/-! PAIR-CHARTS. Two linear equations in the reciprocal chart, with all moving coefficients retained. -/
@[expose] public section
namespace MultiplicationBudget.PairB
open Filter Topology Set ABCCommon Polynomial
noncomputable section

def weight (z : Data) (t : ℝ) := 1 - t*z.2.2 0

def Y₁ (z : Data) (t : ℝ) :=
  -t^3*z.2.2 3 + t^2*z.2.2 1 + t*z.1 5 - t*weight z t*z.1 5

def Y₂ (z : Data) (t r u : ℝ) :=
  -t^3*z.2.2 4 + t^2*z.2.2 2 + t*z.1 6 - t*weight z t*z.1 6 +
    t^2*((-r*t)*z.1 5 - (z.1 0 + u)*(-z.2.1 3*t))

lemma two_rows (z : Data) (t r u v c f : ℝ) :
    hom (trial z t r u v c f) 1 t 0 = Y₁ z t + weight z t*(u + t*c) ∧
    hom (trial z t r u v c f) 1 t 1 = Y₂ z t r u + weight z t*(v + t*f) := by
  constructor <;> simp [hom,trial,tC,tJ,ta,tc,tf,ρ,Y₁,Y₂,weight] <;> ring

lemma at_zero (z : Data) (r u v c f : ℝ) :
    hom (trial z 0 r u v c f) 1 0 2 = 2*u*v := by
  rw [hom_zero]
  simp [atPole,trial]

def parallelRow (t k w a u y : ℝ) :=
  (k*(y+w*u)-a)/(1-k*w*t)

lemma solve_parallelRow {t k w a u y : ℝ} (h : 1-k*w*t ≠ 0) :
    parallelRow t k w a u y + a =
      k*(y+w*(u+t*parallelRow t k w a u y)) := by
  unfold parallelRow
  field_simp
  ring

def vanishingRow (t k w a c y : ℝ) :=
  (k*(c+a)-y)/w-t*c

lemma solve_vanishingRow {t k w a c y : ℝ} (h : w ≠ 0) :
    y+w*(vanishingRow t k w a c y + t*c) = k*(c+a) := by
  unfold vanishingRow
  field_simp
  ring

end
end MultiplicationBudget.PairB
