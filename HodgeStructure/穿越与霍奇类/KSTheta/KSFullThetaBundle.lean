import KSFullThetaAtlas

namespace KSSeed.LatticeMap
open KSTorus Complex
open scoped Matrix Manifold ContDiff
noncomputable section

variable (L : LatticeMap)

def bundle : VectorBundleCore ℂ Surface Column Surface where
  baseSet i := (P.chart i).source
  isOpen_baseSet i := (P.chart i).open_source
  indexAt x := x
  mem_baseSet_at x := P.source x
  coordChange := L.change
  coordChange_self i _ e := L.reflexive i e
  continuousOn_coordChange i j := (L.transitionAnalytic i j).continuousOn
  coordChange_comp i j k _ e := L.transitive i j k e.1 e.2

instance holo : L.bundle.IsContMDiff 𝓘(ℂ,P.Space) ω := ⟨L.transitionAnalytic⟩

theorem vector : ContMDiffVectorBundle ω Column L.bundle.Fiber 𝓘(ℂ,P.Space) := by
  infer_instance

theorem rank (x : Surface) : Module.finrank ℂ (L.bundle.Fiber x) = 2 := by
  change Module.finrank ℂ (Fin 2 → ℂ) = 2
  simp

def factor (a : Period) (x : Pair) := divide (L.indices a) (L.matrix x)

theorem mulDiag (a : Period) (x : Pair) (v : Column) :
    (L.pull a x *ᵥ v) 1 = L.factor a x * v 1 := by
  simp [pull,step,factor,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

theorem fixes (a : Period) (x : Pair) (w : ℂ) : L.pull a x *ᵥ ![w,0] = ![w,0] := by
  funext i
  fin_cases i <;> simp [pull,step,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

theorem diagUnit (a : Period) (x : Pair) : L.factor a x ≠ 0 := div_ne_zero (unit _ _) (unit _ _)

theorem cocycle (a b : Period) (x : Pair) :
    L.factor (a+b) x = L.factor a (x+displacement b) * L.factor b x := by
  have t := congrArg (fun T : R2 => (T *ᵥ ![0,1]) 1) (L.pullPlus a b x)
  simp only [←Matrix.mulVec_mulVec,L.mulDiag,Matrix.cons_val_one,Matrix.cons_val_zero,mul_one] at t
  exact t

theorem factorAnalytic (a : Period) : ContDiff ℂ ω (L.factor a) := by
  have h := contDiff_clm_apply_iff.mp ((stepAnalytic (L.indices a)).comp L.matrix.contDiff) ![0,1]
  have k := contDiff_pi.mp h 1
  have e (x : Pair) : op (step (L.indices a) (L.matrix x)) ![0,1] 1 = L.factor a x := by
    exact (L.mulDiag a x ![0,1]).trans (mul_one _)
  simpa only [Function.comp_apply,e] using k

theorem quotientTransition (i j x : Surface) (v : Column) :
    L.bundle.coordChange i j x v 1 = L.factor (shift i j x) (localZ i x) * v 1 :=
  L.mulDiag _ _ _

theorem trivialBlock (i j x : Surface) (w : ℂ) :
    L.bundle.coordChange i j x ![w,0] = ![w,0] :=
  L.fixes _ _ _

end
end KSSeed.LatticeMap
