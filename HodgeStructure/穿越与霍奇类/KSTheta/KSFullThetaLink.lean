import KSFullThetaCoordinates

namespace KSSeed
open KSTorus Filter Topology
open scoped Manifold ContDiff
noncomputable section

def localZ (i x : Surface) : Pair := cover (P.chart i x)

def overlap (i j : Surface) := (P.chart i).source ∩ (P.chart j).source

theorem projects {i x : Surface} (p : x ∈ (P.chart i).source) :
    quotient (localZ i x) = x := by
  change P.exp (cover.symm (cover (P.chart i x))) = x
  rw [cover.symm_apply_apply,←P.chartInverse i]
  exact (P.chart i).left_inv p

theorem gap {i j x : Surface} (h : x ∈ overlap i j) :
    ∃ a : Period, displacement a = localZ j x-localZ i x :=
  (quotientKernel _).mp (by rw [map_sub,projects h.1,projects h.2,sub_self])

def shift (i j x : Surface) : Period := by
  classical
  exact if h : x ∈ overlap i j then Classical.choose (gap h) else 0

theorem trans {i j x : Surface} (h : x ∈ overlap i j) :
    displacement (shift i j x) = localZ j x - localZ i x := by
  rw [shift,dite_eq_left h]
  exact Classical.choose_spec (gap h)

theorem self {i x : Surface} (h : x ∈ (P.chart i).source) : shift i i x = 0 := by
  apply displacementInjective
  rw [trans (i:=i) (j:=i) ⟨h,h⟩,sub_self]
  simp [displacement]
  rfl

theorem composition {i j k x : Surface} (h : x ∈ overlap i j) (e : x ∈ (P.chart k).source) :
    shift j k x + shift i j x = shift i k x := by
  apply displacementInjective
  rw [displace,trans (i:=j) (j:=k) ⟨h.2,e⟩,trans h,trans (i:=i) (j:=k) ⟨h.1,e⟩]
  abel

theorem locallyConstant {i j x : Surface} (h : x ∈ overlap i j) :
    ∀ᶠ y in 𝓝 x, shift i j y = shift i j x := by
  have a : P.exp (P.chart i x) = x := by rw [←P.chartInverse i]; exact (P.chart i).left_inv h.1
  have e : P.exp (P.chart i x) ∈ (P.chart j).source := by rw [a]; exact h.2
  have u : IsOpen (overlap i j) := (P.chart i).open_source.inter (P.chart j).open_source
  filter_upwards [((P.chart i).continuousAt h.1).eventually (P.transition e),u.mem_nhds h] with y hy d
  have b : P.exp (P.chart i y) = y := by rw [←P.chartInverse i]; exact (P.chart i).left_inv d.1
  apply displacementInjective
  rw [trans d,trans h]
  rw [b,a] at hy
  simp only [localZ,hy,map_add,map_sub]
  abel

theorem chartAnalytic (i : Surface) {x : Surface} (h : x ∈ (P.chart i).source) :
    ContMDiffAt 𝓘(ℂ,P.Space) 𝓘(ℂ,Pair) ω (localZ i) x := by
  have u : ContMDiffAt 𝓘(ℂ,P.Space) 𝓘(ℂ,P.Space) ω (P.chart i) x :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas i) h
  exact cover.toContinuousLinearMap.contDiff.contMDiff.contMDiffAt.comp x u

theorem chartwise {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : Period → Pair → F) (hf : ∀ m, ContDiff ℂ ω (f m))
    (i j : Surface) : ContMDiffOn 𝓘(ℂ,P.Space) 𝓘(ℂ,F) ω
      (fun x => f (shift i j x) (localZ i x)) (overlap i j) := by
  intro x h
  apply ContMDiffAt.contMDiffWithinAt
  have a := (hf (shift i j x)).contMDiff.contMDiffAt.comp x (chartAnalytic i h.1)
  apply a.congr_of_eventuallyEq
  filter_upwards [locallyConstant h] with y hy
  simp only [hy,Function.comp_apply]

end
end KSSeed
