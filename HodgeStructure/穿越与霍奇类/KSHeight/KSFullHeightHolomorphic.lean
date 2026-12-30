import KSFullHeightMaps

namespace KSHeight
open KSSeed KSOuter KSOuter.Atlas Filter Topology Bundle
open scoped Matrix Manifold ContDiff
noncomputable section

variable {I J B : Type*} [Fintype B] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (F : I → Slot B) (H : J → Slot B) (L M : Multiplier B)

def onRay (G : Base B → Rect I J) (t : Ambient B) (c : B → ℤ) : Prop :=
  ContMDiff 𝓘(ℂ,Pair) (𝓘(ℂ,Ambient B).prod 𝓘(ℂ,Map I J)) ω
    (arrowSection F H L M G ∘ (project ∘ Data.tracePoint t c))

theorem contRay (t : Ambient B) (c : B → ℤ) :
    ContDiff ℂ ω (Data.tracePoint t c) :=
  contDiff_const.add (KSOuter.column c).contDiff

theorem chartEntire (G : Base B → Rect I J) (t : Ambient B) (c : B → ℤ)
    (h : onRay F H L M G t c) (w : Pair) :
    ContDiffAt ℂ ω (fun z => op
      (localArrow F H L M G (project (Data.tracePoint t c w))
        (project (Data.tracePoint t c z)))) w := by
  have r := ((contMDiffAt_hom_bundle
    (arrowSection F H L M G ∘ (project ∘ Data.tracePoint t c))).mp (h w)).2
  apply r.contDiffAt.congr_of_eventuallyEq
  have e := (contRay t c).continuous.continuousAt (x:=w)
  filter_upwards [e.eventually (inChart _)] with x hx
  exact (arrowCoordinates F H L M G hx).symm

theorem coverEntire (G : Base B → Rect I J) (t : Ambient B) (c : B → ℤ)
    (h : onRay F H L M G t c) (i : Bits J) (j : Bits I) :
    Differentiable ℂ (fun z => lifted F H L M G (Data.tracePoint t c z) i j) := by
  intro w
  have b (a : KSOuter.Lattice B) :
      ContDiffAt ℂ ω (fun z => operator (total H M a (Data.tracePoint t c z+embed (-a)))) w :=
    ((analyticTotal H M a).comp ((contRay t c).add contDiff_const)).contDiffAt
  let d := start (Data.tracePoint t c w)
  have u := b (-d)
  rw [neg_neg] at u
  have e := (u.clm_comp (chartEntire F H L M G t c h w)).clm_comp
    ((analyticTotal F L d).comp (contRay t c)).contDiffAt
  apply entries (g:=fun z => lifted F H L M G (Data.tracePoint t c z)) _ i j
  apply e.congr_of_eventuallyEq
  filter_upwards [(contRay t c).continuous.continuousAt.eventually
     (identityChart F H L M G (Data.tracePoint t c w))] with z hz
  rw [hz,before,after]
  rfl

variable [DecidableEq B]

def regular (S : Shape I B) (t : Ambient B) (f : ∀ x, MapFibre F H L M x) : Prop :=
  ContMDiff 𝓘(ℂ,Ambient B) (𝓘(ℂ,Ambient B).prod 𝓘(ℂ,Map I J)) ω
    (fun x => TotalSpace.mk' (Map I J) (observed S t x) (f (observed S t x)) :
      Ambient B → TotalSpace (Map I J) (MapFibre F H L M))

theorem rayRegular (S : Shape I B) (t : Ambient B) (f : ∀ x, MapFibre F H L M x)
    (h : regular F H L M S t f) (G : Base B → Rect I J) (hg : ∀ x, op (G x) = f x)
    (c : B → ℤ) (e : KSHeight.fixed S c) : onRay F H L M G t c := by
  let r : Ambient B → TotalSpace (Map I J) (MapFibre F H L M) :=
      fun x => TotalSpace.mk' (Map I J) (observed S t x) (f (observed S t x))
  have p : arrowSection F H L M G ∘ (project ∘ Data.tracePoint t c) = r ∘ align S c := by
    funext x
    rw [Function.comp_apply,Function.comp_apply,←writes S c e t x,arrowSection,hg]
    rfl
  rw [onRay,p]
  exact ContMDiff.comp h (align S c).contDiff.contMDiff

end
end KSHeight