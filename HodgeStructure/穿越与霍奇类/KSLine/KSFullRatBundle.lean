import KSFullRatCech

namespace KSGram
open KSFull KSClifford KSTorus
open scoped Matrix Manifold ContDiff
noncomputable section
variable {P : M32} {Z : KSFull.Mat}

abbrev MapOne := ℂ →L[ℂ] ℂ

def transport (P : M32) (Z : KSFull.Mat) (a : Lattice) (x : P.Space) : MapOne :=
  factor P Z a x • ContinuousLinearMap.id ℂ ℂ

def transition (P : M32) (Z : KSFull.Mat) (i j x : Base) : MapOne :=
  transport P Z (shift P i j x) (P.chart i x)

theorem acted (P : M32) (Z : KSFull.Mat) (i j x : Base) (u : ℂ) :
    transition P Z i j x u = factor P Z (shift P i j x) (P.chart i x) * u := rfl

theorem transportAnalytic (P : M32) (Z : KSFull.Mat) (a : Lattice) :
    ContDiff ℂ ω (transport P Z a) :=
  (factorAnalytic P Z a).smul contDiff_const

theorem transitionAnalytic (P : M32) (Z : KSFull.Mat) (i j : Base) :
    ContMDiffOn 𝓘(ℂ,P.Space) 𝓘(ℂ,MapOne) ω (transition P Z i j) (overlap P i j) :=
  analyticOverlap P (transport P Z) (transportAnalytic P Z) i j

theorem reflexive (P : M32) (Z : KSFull.Mat) (i : Base) {x : Base}
    (e : x ∈ (P.chart i).source) (u : ℂ) : transition P Z i i x u = u := by
  rw [acted,shiftSelf P i e,factorZero,one_mul]

theorem transitive (h : atPoint P (overR Z)) (i j k : Base) {x : Base}
    (e : x ∈ overlap P i j) (d : x ∈ (P.chart k).source) (u : ℂ) :
    transition P Z j k x (transition P Z i j x u) = transition P Z i k x u := by
  have z : P.chart j x = P.chart i x + deck P (shift P i j x) := by
    rw [shiftChart P i j e,add_sub_cancel]
  rw [acted,acted,acted,z,←mul_assoc,factorLaw h,shiftPlus P i j k e d]

def holLine (h : atPoint P (overR Z)) : VectorBundleCore ℂ Base ℂ Base where
  baseSet i := (P.chart i).source
  isOpen_baseSet i := (P.chart i).open_source
  indexAt x := x
  mem_baseSet_at x := P.source x
  coordChange := transition P Z
  coordChange_self i _x e := reflexive P Z i e
  continuousOn_coordChange i j := (transitionAnalytic P Z i j).continuousOn
  coordChange_comp i j k _x e := transitive h i j k e.1 e.2

instance holo (h : atPoint P (overR Z)) : (holLine h).IsContMDiff 𝓘(ℂ,P.Space) ω :=
  ⟨transitionAnalytic P Z⟩

theorem vector (h : atPoint P (overR Z)) :
    ContMDiffVectorBundle ω ℂ (holLine h).Fiber 𝓘(ℂ,P.Space) := by infer_instance

theorem rankOneFiber (h : atPoint P (overR Z)) (x : Base) :
    Module.finrank ℂ ((holLine h).Fiber x) = 1 := by
  change Module.finrank ℂ ℂ = 1
  exact Module.finrank_self _

theorem transitionFormula (h : atPoint P (overR Z)) (i j x : Base) (u : ℂ) :
    (holLine h).coordChange i j x u =
      Complex.exp (exponent P Z (shift P i j x) (P.chart i x) * omega2) * u := rfl

end
end KSGram
