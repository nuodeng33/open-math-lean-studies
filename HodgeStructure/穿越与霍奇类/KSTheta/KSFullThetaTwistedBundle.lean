import KSFullThetaTwist

namespace KSSeed.LatticeMap
open Complex
open scoped Matrix Manifold ContDiff
noncomputable section
variable (L : LatticeMap)

def twisted (i j x : Surface) := op (L.twist (shift i j x) (localZ i x))

theorem twistAnalytic (a : Period) : ContDiff ℂ ω (fun x => op (L.twist a x)) := by
  apply contDiff_clm_apply_iff.mpr
  intro u
  have p := ((L.factorAnalytic a).inv (fun x => L.diagUnit a x)).pow 2
  have q := contDiff_clm_apply_iff.mp
      ((stepAnalytic ((doubled L).indices a)).comp (doubled L).matrix.contDiff) u
  simp only [opEval,twist,Matrix.smul_mulVec]
  exact p.smul q

theorem twistedAnalytic (i j : Surface) :
    ContMDiffOn 𝓘(ℂ,P.Space) 𝓘(ℂ,FibreMap) ω (L.twisted i j) (overlap i j) :=
  chartwise (fun a z => op (L.twist a z)) L.twistAnalytic i j

def finalBundle : VectorBundleCore ℂ Surface Column Surface where
  baseSet i := (P.chart i).source
  isOpen_baseSet i := (P.chart i).open_source
  indexAt x := x
  mem_baseSet_at x := P.source x
  coordChange := L.twisted
  coordChange_self i _x h u := by rw [twisted,self h,L.twistZero,opEval,Matrix.one_mulVec]
  continuousOn_coordChange i j := (L.twistedAnalytic i j).continuousOn
  coordChange_comp i j k x h u := by
    have a : x ∈ overlap i j := h.1
    have b : x ∈ (P.chart k).source := h.2
    rw [twisted,twisted,twisted,←composition a b,L.twistLaw,trans a,add_sub_cancel,
        opEval,opEval,opEval,Matrix.mulVec_mulVec]

instance finalHolo : L.finalBundle.IsContMDiff 𝓘(ℂ,P.Space) ω := ⟨L.twistedAnalytic⟩

theorem finalVector : ContMDiffVectorBundle ω Column L.finalBundle.Fiber 𝓘(ℂ,P.Space) := by
  infer_instance

theorem finalRank (x : Surface) : Module.finrank ℂ (L.finalBundle.Fiber x) = 2 := by
  change Module.finrank ℂ (Fin 2 → ℂ) = 2
  simp

theorem finalExtension (i j x : Surface) (w : ℂ) (v : Column) :
    L.finalBundle.coordChange i j x ![w,0] =
      ![(L.factor (shift i j x) (localZ i x))⁻¹^2*w,0] ∧
    (L.finalBundle.coordChange i j x v) 1 =
      L.factor (shift i j x) (localZ i x) ^ 2 * v 1 :=
  ⟨L.firstLine _ _ _,L.lastLine _ _ _⟩

end
end KSSeed.LatticeMap
