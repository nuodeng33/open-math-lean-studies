import FirstPeakOcticRankCore

/-! The affine chart with the odd fifth slot equal to one has five scalar
coordinates. The linear directions never occupy a packed exponent. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank
open Integer MultiplicationBudget.BReflection.TransferBase64
variable {K : Type} [Field K]

def place (x t c r b : K) : ℕ → K
  | 0 => x
  | 1 => t
  | 2 => c
  | 3 => r
  | 4 => b
  | _ => 1

theorem place_key (x t c r b : K) (m : ℕ) :
    evalMKey (place x t c r b) 43 0 m =
      x^(m%64)*(t^(m/64%64)*(c^(m/64/64%64)*(r^(m/64/64/64%64)*
        (b^(m/64/64/64/64%64)*evalMKey (place x t c r b) 38 5 (m/64/64/64/64/64))))) := by
  rfl

#print axioms place
#print axioms place_key
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank
