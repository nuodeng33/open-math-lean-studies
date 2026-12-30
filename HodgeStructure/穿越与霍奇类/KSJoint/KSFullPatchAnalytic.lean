import KSFullPatchTransform

namespace KSPatch
open KSSeed KSOuter Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

theorem complexSplit (k : Fin 6) : ContDiff ℂ ω (split (A:=Pair) k) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases k <;> fin_cases i <;>
    simp [split,tuple,vector,KSLocal.Chart.split,KSLocal.Chart.crossing,
      KSLocal.Chart.h,KSLocal.Chart.other] <;> fun_prop

theorem complexGlue (k : Fin 6) : ContDiff ℂ ω (glue (A:=Pair) k) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases k <;> fin_cases i <;>
    simp [glue,vector,tuple,KSLocal.Chart.unsplit] <;> fun_prop

theorem complexArrange : ContDiff ℂ ω arrange := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [arrange] <;> fun_prop

theorem complexUnpack : ContDiff ℂ ω unpack := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [unpack] <;> fun_prop

theorem complexTransform (b : Bool) : ContDiff ℂ ω (transform b) := by
  apply contDiff_pi.mpr
  intro i
  exact (show ContDiff ℂ ω lambda by unfold lambda;fun_prop).comp
    (line ((forward b) i)).contDiff

theorem complexInverse (b : Bool) : ContDiff ℂ ω (opposite b) := by
  have u : ContDiff ℂ ω (fun z : W => invLambda ∘ z) := by
    apply contDiff_pi.mpr
    intro i
    exact (show ContDiff ℂ ω invLambda by unfold invLambda;fun_prop).comp
      (ContinuousLinearMap.proj i : W →L[ℂ] Pair).contDiff
  exact (contDiff_const (c:=(2:ℂ)⁻¹)).smul ((applyRows (backward b)).contDiff.comp u)

theorem codeAnalytic (b : Bool) (k : Fin 6) : ContDiff ℂ ω (code b k) :=
  complexUnpack.comp ((complexSplit k).comp (complexTransform b))

theorem reverseAnalytic (b : Bool) (k : Fin 6) : ContDiff ℂ ω (reverse b k) :=
  (complexInverse b).comp ((complexGlue k).comp complexArrange)

end
end KSPatch