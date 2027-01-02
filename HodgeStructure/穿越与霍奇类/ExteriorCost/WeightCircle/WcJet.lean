import WcBase
noncomputable section
namespace WeightCircle

structure Jet where
  two : ℝ
  four : ℝ

namespace Jet
variable {ι : Type} [Fintype ι]

def mul (x y : Jet) : Jet :=
   ⟨x.two + y.two, x.four + y.four + x.two*y.two⟩

def batch (f : ι → Jet) : Jet :=
   ⟨∑ i, (f i).two, (∑ i, (f i).four) +
     ((∑ i, (f i).two)^2 - ∑ i, (f i).two^2)/2⟩

def trace2 (x : Jet) := 2*x.two

def trace4 (x : Jet) := 24*(x.four - x.two^2 / 2)

theorem add2 (x y : Jet) : (x.mul y).trace2 = x.trace2 + y.trace2 := by
  unfold mul trace2; dsimp; ring

theorem add4 (x y : Jet) : (x.mul y).trace4 = x.trace4 + y.trace4 := by
  unfold mul trace4; dsimp; ring

theorem batch2 (f : ι → Jet) : (batch f).trace2 = ∑ i, (f i).trace2 := by
  simp only [batch,trace2,Finset.mul_sum]

theorem batch4 (f : ι → Jet) : (batch f).trace4 = ∑ i, (f i).trace4 := by
  simp only [batch,trace4,← Finset.mul_sum,Finset.sum_sub_distrib,div_eq_mul_inv,← Finset.sum_mul]
  ring

end Jet
end WeightCircle
