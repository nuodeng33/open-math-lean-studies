import KSFullTotalLawCoupled

namespace KSOctet
open Filter Topology KSPatch KSOuter
open scoped Matrix Manifold ContDiff
noncomputable section

open scoped Classical

abbrev Points := D × D
abbrev Coordinates := W × W
abbrev Opened := TopologicalSpace.Opens Points

def project (x : Coordinates) : Points := (Atlas.project x.1,Atlas.project x.2)

theorem projecting : Continuous project :=
  (Atlas.projContinuous.comp continuous_fst).prodMk (Atlas.projContinuous.comp continuous_snd)

def holAt (x : Coordinates) (f : Coordinates → ℂ) :=
  ContDiffAt ℝ ∞ f x ∧ DifferentiableAt ℂ f x

theorem replace {f g : Coordinates → ℂ} {x : Coordinates} (h : holAt x f)
    (e : f =ᶠ[𝓝 x] g) : holAt x g :=
  ⟨h.1.congr_of_eventuallyEq e.symm,h.2.congr_of_eventuallyEq e.symm⟩

variable {Ω Ψ : Opened}

theorem near {x : Coordinates} (e : project x ∈ Ω) : ∀ᶠ z in 𝓝 x, project z ∈ Ω :=
  (Ω.isOpen.preimage projecting).mem_nhds e

def ambient (f : Ω → ℂ) (x : Coordinates) : ℂ :=
  if h : project x ∈ Ω then f ⟨project x,h⟩ else 0

theorem atPoint (f : Ω → ℂ) {x : Coordinates} (h : project x ∈ Ω) :
    ambient f x=f ⟨project x,h⟩ :=
  dite_eq_left h

def regular (f : Ω → ℂ) := ∀ x : Coordinates, project x ∈ Ω → holAt x (ambient f)

theorem byAgreement {f : Ω → ℂ} {g : Ψ → ℂ} (a : regular g)
    {x : Coordinates} (p : project x ∈ Ω) (q : project x ∈ Ψ)
    (e : ∀ y : Points, ∀ m : y ∈ Ω, ∀ n : y ∈ Ψ, g ⟨y,n⟩=f ⟨y,m⟩) :
    holAt x (ambient f) := by
  apply replace (a x q)
  filter_upwards [near p,near q] with z s t
  rw [atPoint _ s,atPoint _ t]
  exact e _ s t

end
end KSOctet