import KSFullVeilCompare

namespace KSVeil
open KSSeed KSOuter Finset
open scoped Matrix Manifold ContDiff
noncomputable section

open scoped KSOuter.Atlas
open KSHeight

abbrev F (p : KSGrid.Node) := factors p.1 p.2 0
abbrev L (p : KSGrid.Node) := full p.1 p.2

def model (p : KSGrid.Node) := Atlas.bundle (F p) (L p)

theorem atlas (p : KSGrid.Node) :
    ContMDiffVectorBundle ω (Atlas.Column (KSHeight.Joint p.1 p.2))
      (model p).Fiber 𝓘(ℂ,Whole) :=
  Atlas.vector _ _

theorem rank (p : KSGrid.Node) (x : Atlas.Base Atlas.Eight) :
    Module.finrank ℂ ((model p).Fiber x) = 2^(4-2*level p.1) * 2^(4-2*level p.2) := by
  rw [model,Atlas.dimension]
  simp [active,pow_add]

theorem assignment (p : KSGrid.Node) (i y x : Atlas.Base Atlas.Eight) :
    (model p).coordChange i y x =
      Atlas.operator (multiplier.value (Atlas.change i y x) (Atlas.chart i x) •
        tensorRows p.1 p.2 (Atlas.change i y x) (Atlas.chart i x)) := by
  rw [←ambientFormula]
  rfl

theorem scalar (p : KSGrid.Node) (r : KSGrid.Component p)
    (f : ∀ x, Atlas.EndFibre (F p) (L p) x)
    (h : Atlas.holomorphicOn (F p) (L p) (pair p.1 p.2) (KSTag.base p r) f) :
    ∃ c : ℂ, ∀ y ∈ KSTag.sheet p r,
      ∀ z : (model p).Fiber y, f y z = c • z :=
  KSTag.scalar p r _ _ f h

def admissible (p : KSGrid.Node) (r : KSGrid.Component p) :=
  (∀ (x : Whole) (a : Net),
    (pair p.1 p.2).admissible a →
    (pair p.1 p.2).onSupport (KSTag.base p r) x →
    Atlas.total (F p) (L p) a x =
      Atlas.total (F p) (twist p.1 p.2 (KSTag.base p r)) a x)

def accepts (r u : KSTag.Records) :=
  into r.1.1 r.1.2 u.1.1 u.1.2 0 0 (L r.1) (L u.1) (KSTag.base r.1 r.2)

theorem all (r : KSTag.Records) :
    let p := r.1
    let b := r.2
    ContMDiffVectorBundle ω (Atlas.Column (Joint p.1 p.2))
      (model p).Fiber 𝓘(ℂ,Whole) ∧
    (∀ x, Module.finrank ℂ ((model p).Fiber x) = 2^(4-2*level p.1)*2^(4-2*level p.2)) ∧
    (∀ i y x, (model p).coordChange i y x =
      Atlas.operator (multiplier.value (Atlas.change i y x) (Atlas.chart i x) •
        tensorRows p.1 p.2 (Atlas.change i y x) (Atlas.chart i x))) ∧
    admissible p b ∧
    KSHeight.flat (twist p.1 p.2 (KSTag.base p b)) ∧
    (∀ f : ∀ x, Atlas.EndFibre (F p) (L p) x,
      Atlas.holomorphicOn (F p) (L p) (pair p.1 p.2) (KSTag.base p b) f →
      ∃ c : ℂ, ∀ y ∈ KSTag.sheet p b, ∀ z : (model p).Fiber y, f y z = c • z) ∧
    (∀ u : KSTag.Records, KSTag.sheet p b = KSTag.sheet u.1 u.2 →
       accepts r u → accepts u r → r=u) :=
  ⟨atlas _,rank _,assignment _,sameCharts _ _ _,zeroDegree _ _ _,scalar _ _,
    fun u => uniqueLabel r u⟩

end
end KSVeil