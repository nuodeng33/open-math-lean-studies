module

public import OrderedB.Raw
public import OrderedB.Generic

/-! Connection between the centered slice and the unmodified 33-input program. -/
@[expose] public section
namespace MultiplicationBudget.OrderedB
open Filter Topology Polynomial Rank32 Chart
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000

variable {R : Type*}
theorem centered_raw [CommRing R] (z : Rest R) (u v : R) : raw (assemble z u v) = Y z u v := by
  have hm : coefficients (C ∘ assemble z u v) 0 1 =
      ![C 0,0,C (z 1),C (z 0)+1,C (z 2),C (z 0),C (z 6),C (z 7),C (z 3),C (z 4),C (z 5),
        C (z 10),C (z 11),C (z 12),C v,C u,C (z 8),C (z 9),C (z 18),C (z 19),C (z 20),C (z 21),
        C (z 13),C (z 14),C (z 15),C (z 16),C (z 17),C (z 22),C (z 23),C (z 24),C (z 25),
        C (z 26),C (z 27),C (z 28),C 1] := rfl
  rw [raw,program,hm]
  have ha : ((X*X+C (0:R)*X) * (X*X+0*X) : R[X]) = X^4 := by rw [map_zero]; ring
  have hb : (X^4 + C (z 1) * X + (C (z 0)+1)*(X*X)) *
      (X^4 + C (z 2) * X + C (z 0) * (X*X)) = oct z := by
    rw [oct,lin2,lin2,map_add,map_one]
    ring
  have hc : (X^4+C (z 6)*X+C (z 7)*(X*X)) *
      (oct z+C (z 3)*X+C (z 4)*(X*X)+C (z 5)*X^4) = tw z := by
    rw [tw,lin4,lin2,lin2]
    ring
  have hd : (oct z+C (z 10)*X+C (z 11)*(X*X)+C (z 12)*X^4) *
      (tw z+C v*X+C u*(X*X)+C (z 8)*X^4+C (z 9)*oct z) = twenty z u v := by
    unfold twenty J mix8 lin4 lin2
    ring
  have he : (tw z+C (z 18)*X+C (z 19)*(X*X)+C (z 20)*X^4+C (z 21)*oct z) *
      (twenty z u v+C (z 13)*X+C (z 14)*(X*X)+C (z 15)*X^4+C (z 16)*oct z+C (z 17)*tw z) =
      last z u v := by
    unfold last addend rightFactor mix8 lin4 lin2
    ring
  simp only [wire,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val,Fin.isValue,ha,hb,hc,hd,he]
  rw [Y,low,mix8,lin4,lin2,map_one]
  ring

lemma centered_budget (z : Rest ℝ) (u v : ℝ) : Computes (inputs ℝ) 6 (Y z u v) := by
  rw [← centered_raw]
  exact (raw_budget _).1

end
end MultiplicationBudget.OrderedB
