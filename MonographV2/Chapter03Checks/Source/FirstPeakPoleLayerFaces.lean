import FirstPeakPoleLayerBounds

/-! The first coordinate records the grading. It is reset only after each normalized monomial has been divided by its scaling factors. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Weighted
open MF25.ReflectionSixthPacket Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 65000


def sym (i : ℕ) : Expr := .lit (atom i 0)
variable {K : Type} [Field K] [CharZero K] (w : ℕ → K)

theorem sym_read (i : ℕ) (h : i<42) : (sym i).read (adjust w)=w (i+1) := by
  change value (adjust w) (atom i 0)=_
  rw [value_atom _ h (by decide),pow_zero,one_mul,adjust,ite_eq_right (by omega)]

theorem from_face (h : w 0=1) (n : ℚ) (p : RP) (q : Expr)
    (e : Expr.agrees 0 (num n*Expr.lit (clear p)) q=true) :
    algebraMap ℚ K n*value w p=q.read (adjust w) := by
  have z : adjust w 0^(0+1)=0 := by rw [pow_one];rfl
  have a := Expr.eq_of_agrees _ z e
  rw [Expr.read_mul,num_read] at a
  rw [clean w h]
  exact a

#print axioms sym_read
#print axioms from_face
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Weighted
