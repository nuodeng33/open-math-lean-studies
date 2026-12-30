import KSFullRatOneForm

namespace KSGram
open KSFull KSClifford KSTorus
open scoped Matrix Manifold ContDiff
noncomputable section

theorem logDerivative (P : M32) (Z : KSFull.Mat) (a : Lattice) (z : P.Space) :
    HasFDerivAt (fun x => exponent P Z a x * omega2) (-(handle P (overR Z) (deck P a))) z := by
  have b : (fun x => exponent P Z a x * omega2) = fun x =>
      (-(handle P (overR Z) (deck P a))) x + exponent P Z a 0 * omega2 := by
    funext x
    have t : helix P (overR Z) 0 (deck P a) = 0 :=
      (helixLinear P (overR Z) (deck P a)).map_zero
    change _ = -(handle P (overR Z) (deck P a) x) + _
    rw [exponent,exponent,t,handleAt]
    ring
  rw [b]
  exact (ContinuousLinearMap.hasFDerivAt (𝕜:=ℝ) (E:=P.Space) (F:=ℂ)
    (-(handle P (overR Z) (deck P a))) (x:=z)).add_const _

theorem descentDerivative (P : M32) (Z : KSFull.Mat) (a : Lattice) (z v : P.Space) :
    fderiv ℝ (factor P Z a) z v + handle P (overR Z) (z+deck P a) v * factor P Z a z =
     factor P Z a z * handle P (overR Z) z v := by
  have p : fderiv ℝ (factor P Z a) z =
      factor P Z a z • (-(handle P (overR Z) (deck P a))) :=
    (logDerivative P Z a z).cexp.fderiv
  rw [p]
  change factor P Z a z * -(handle P (overR Z) (deck P a) v) + _ = _
  rw [handleAt,handleAt,handleAt,helixRight]
  ring

theorem connectionDeck (P : M32) (Z : KSFull.Mat) (a : Lattice)
    (z : P.Space) (v : Fin 1 → P.Space) :
    fderiv ℝ (factor P Z a) z (v 0) +
    connection P (overR Z) (z+deck P a) v * factor P Z a z =
    factor P Z a z * connection P (overR Z) z v :=
  descentDerivative P Z a z (v 0)

theorem curvatureEntry {P : M32} {Z : KSFull.Mat} (h : atPoint P (overR Z))
    (z : P.Space) (i j : C) :
    extDeriv (connection P (overR Z)) z ![deck P (unitCoord i),deck P (unitCoord j)] /
      omega2 = (Z i j:ℂ) := by
  rw [curvature h]
  have e (a : Lattice) : P.home.symm (deck P a) = lattice a := P.home.symm_apply_apply _
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,e,cupPair h.1,cupOnUnit h.1]
  push_cast
  rw [mul_div_cancel_left₀ _ omegaNZ]

end
end KSGram
