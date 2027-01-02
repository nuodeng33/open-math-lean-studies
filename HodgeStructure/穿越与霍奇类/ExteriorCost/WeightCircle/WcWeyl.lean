import WcRise
import WcJet

noncomputable section
namespace WeightCircle

def weyl (a T V : ℝ) : Jet :=
  ⟨T/(2*a), (T^2+V)/(16*a*(a+2))+(T^2-V)/(16*a*(a-2))⟩

theorem log2 (a T V : ℝ) : (weyl a T V).trace2 = T/a := by
  unfold Jet.trace2 weyl
  dsimp
  rw [← div_div]
  ring

theorem log4 (a T V : ℝ) (h : 2 < a) :
    (weyl a T V).trace4 = 6*(2*T^2-a*V)/(a^2*(a+2)*(a-2)) := by
  have ha : 0 < a := by linarith
  have hb : 0 < a+2 := by linarith
  have hc : 0 < a-2 := by linarith
  unfold Jet.trace4 weyl
  dsimp
  field_simp
  ring

namespace Row
variable (X : Row)

def before := weyl X.a X.t0 X.v0
def after := weyl X.a X.t1 X.v1

theorem cumulant : X.after.trace4 ≤ X.before.trace4 := by
  rw [after,before,log4 _ _ _ X.high,log4 _ _ _ X.high]
  have hc := X.high
  have ha : 0 < X.a := by linarith
  have hb : 0 < X.a-2 := by linarith
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h := X.vBound
  unfold variation at h
  unfold a
  linarith only [h,X.vPos]

end Row
end WeightCircle
