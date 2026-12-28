module

public import ARealIndexLocal.LinearMatrix

@[expose] public section
namespace MultiplicationBudget.ARealIndexLocal
open Set Filter Topology
noncomputable section

theorem lin2_comp (a b c d e f g h : ℝ) :
    (lin2 a b c d).comp (lin2 e f g h)=
      lin2 (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) := by
  apply ContinuousLinearMap.ext
  intro p
  simp only [ContinuousLinearMap.comp_apply,lin2_apply]
  apply Prod.ext <;> dsimp <;> ring

theorem det2_comp (a b c d e f g h : ℝ) :
    det2 (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h)=
      det2 a b c d * det2 e f g h := by
  unfold det2; ring

theorem det2_congr (a b c d e f g h : ℝ) :
    det2 (a*(e*a+f*c)+c*(g*a+h*c)) (a*(e*b+f*d)+c*(g*b+h*d))
      (b*(e*a+f*c)+d*(g*a+h*c)) (b*(e*b+f*d)+d*(g*b+h*d))=
        (det2 a b c d)^2*det2 e f g h := by
  unfold det2; ring

theorem det2_congr_sign (a b c d e f g h : ℝ) (hD : det2 a b c d≠0) :
    0<det2 (a*(e*a+f*c)+c*(g*a+h*c)) (a*(e*b+f*d)+c*(g*b+h*d))
      (b*(e*a+f*c)+d*(g*a+h*c)) (b*(e*b+f*d)+d*(g*b+h*d)) ↔
        0<det2 e f g h := by
  rw [det2_congr]
  exact mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hD)

end
end MultiplicationBudget.ARealIndexLocal
