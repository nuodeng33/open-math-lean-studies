module

public import ARealIndexLocal.CoordinateDet
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

@[expose] public section
namespace MultiplicationBudget.ARealIndexLocal
open Set Filter Topology
noncomputable section

theorem pulled_derivative (W F : (ℝ × ℝ) → ℝ × ℝ)
    (C : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (x : ℝ × ℝ)
    (a b c d e f g h : ℝ)
    (hW : HasFDerivAt W (lin2 e f g h) (F x))
    (hF : HasFDerivAt F (lin2 a b c d) x)
    (hC : DifferentiableAt ℝ C x) (hCt : C x=lin2 a c b d)
    (h0 : W (F x)=0) :
    HasFDerivAt (fun z => C z (W (F z)))
      (lin2 (a*(e*a+f*c)+c*(g*a+h*c)) (a*(e*b+f*d)+c*(g*b+h*d))
         (b*(e*a+f*c)+d*(g*a+h*c)) (b*(e*b+f*d)+d*(g*b+h*d))) x := by
  have hh := hC.hasFDerivAt.clm_apply (hW.comp x hF)
  simp only [Function.comp_apply] at hh
  rw [h0, hCt] at hh
  have hz : (fderiv ℝ C x).flip (0 : ℝ × ℝ)=0 := by
    apply ContinuousLinearMap.ext
    intro p
    simp
  rw [hz, add_zero, lin2_comp,lin2_comp] at hh
  exact hh

end
end MultiplicationBudget.ARealIndexLocal
