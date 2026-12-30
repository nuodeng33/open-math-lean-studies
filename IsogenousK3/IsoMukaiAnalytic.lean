import IsoMukaiCocycle
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Complex.Basic

noncomputable section

namespace IsoMukai

open Set
open scoped Manifold ContDiff

variable {X Y ι κ : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {U : Cover X ι} {V : Cover Y κ} {α : Multiplier U ℂ} {β : Multiplier V ℂ}

/-- Choice of charts for a pullback of the multiplier, on a possibly
finer cover. The pulled transition functions need agree only on overlaps. -/
structure Refinement (α : Multiplier U ℂ) (β : Multiplier V ℂ) (f : Y → X) where
  index : κ → ι
  maps : ∀ i, MapsTo f (V.U i) (U.U (index i))
  value : ∀ i j k, ∀ y ∈ V.U i ∩ V.U j ∩ V.U k,
    α.value (index i) (index j) (index k) (f y) = β.value i j k y

namespace Twisted

variable {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup D] [NormedSpace ℂ D]

def pull (P : Twisted α E) {f : Y → X} (hf : Continuous f) (r : Refinement α β f) :
    Twisted β E where
  T i j y := P.T (r.index i) (r.index j) (f y)
  cont i j := (P.cont _ _).comp hf.continuousOn (fun _ h => ⟨r.maps i h.1, r.maps j h.2⟩)
  self i y hy := P.self _ _ (r.maps i hy)
  comp i j k y hy v := by
    rw [P.comp (r.index i) (r.index j) (r.index k) (f y) ⟨⟨r.maps i hy.1.1,r.maps j hy.1.2⟩,r.maps k hy.2⟩, r.value i j k y hy]

variable {EX HX EY HY : Type*}
  [NormedAddCommGroup EX] [NormedSpace ℂ EX] [TopologicalSpace HX] [ChartedSpace HX X]
  [NormedAddCommGroup EY] [NormedSpace ℂ EY] [TopologicalSpace HY] [ChartedSpace HY Y]
  {I : ModelWithCorners ℂ EX HX} {J : ModelWithCorners ℂ EY HY}

def Holomorphic (P : Twisted α E) (I : ModelWithCorners ℂ EX HX) :=
  ∀ i j, ContMDiffOn I 𝓘(ℂ, E →L[ℂ] E) ω (P.T i j) (U.U i ∩ U.U j)

theorem holomorphic_pull {P : Twisted α E} (hP : P.Holomorphic I)
    {f : Y → X} (hf : ContMDiff J I ω f) (r : Refinement α β f) :
    (P.pull hf.continuous r).Holomorphic J := by
  intro i j
  exact (hP _ _).comp hf.contMDiffOn (fun _ h => ⟨r.maps i h.1, r.maps j h.2⟩)

theorem holomorphic_core {P : Twisted α E} {Q : Twisted α D}
    (hP : P.Holomorphic I) (hQ : Q.Holomorphic I) :
    (P.homCore Q).IsContMDiff I ω where
  contMDiffOn_coordChange i j := by
    have h := hQ j i
    rw [inter_comm] at h
    exact ((hP i j).clm_postcomp (F₁ := D)).clm_comp (h.clm_precomp (F₃ := E))

/-- Analytic descent uses the unmodified transitions. In particular the
partition used in topological untwisting need not be holomorphic. -/
theorem holomorphic_hom {P : Twisted α E} {Q : Twisted α D}
    (hP : P.Holomorphic I) (hQ : Q.Holomorphic I) :
    ContMDiffVectorBundle ω (D →L[ℂ] E) (P.homCore Q).Fiber I := by
  let := holomorphic_core hP hQ
  infer_instance

theorem holomorphic_kernel_product {P : Twisted α E} (hP : P.Holomorphic I)
    {f g : Y → X} (hf : ContMDiff J I ω f) (hg : ContMDiff J I ω g)
    (r : Refinement α β f) (t : Refinement α β g) :
    ContMDiffVectorBundle ω (E →L[ℂ] E)
      ((P.pull hf.continuous r).homCore (P.pull hg.continuous t)).Fiber J :=
  holomorphic_hom (holomorphic_pull hP hf r) (holomorphic_pull hP hg t)

end Twisted

end IsoMukai
