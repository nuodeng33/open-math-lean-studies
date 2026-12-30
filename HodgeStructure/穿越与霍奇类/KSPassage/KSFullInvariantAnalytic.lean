import KSFullProjectionDecompose

namespace KSInvariant
open Filter Topology KSProjection
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSPlane (Δ shift)
open KSPatch (D W)
open KSOuter
open KSSections (Open)
open scoped Classical
variable {k : Fin 6} {Ω Ψ : Domain} {U : Open}

/-- Read the function in the ambient complex coordinates. The inverse of
each chart `Atlas.chart y` is the same map `Atlas.project` on its target. -/
def through (f : Ω → ℂ) (w : W) :=
  if h : Atlas.project w ∈ Ω then f ⟨Atlas.project w,h⟩ else 0

def analytic (f : Ω → ℂ) :=
  ∀ w : W, Atlas.project w ∈ Ω →
    ContDiffAt ℝ ∞ (through f) w ∧ DifferentiableAt ℂ (through f) w

def pull (k : Fin 6) (f : Ω → ℂ) : above k Ω → ℂ := fun x => f (point k x)

theorem via (k : Fin 6) (f : Ω → ℂ) :
    KSSections.extend (above k Ω) (pull k f) = through f ∘ frame k := by
  funext z
  by_cases p : z ∈ above k Ω
  · rw [KSSections.inside _ _ p,Function.comp_apply,through,dite_eq_left (show Atlas.project (frame k z) ∈ Ω from p)]
    rfl
  rw [KSSections.extend,dite_eq_right p,Function.comp_apply,through,
    dite_eq_right (show Atlas.project (frame k z) ∉ Ω from p)]

theorem pullHol (k : Fin 6) {f : Ω → ℂ} (h : analytic f) :
    pull k f ∈ KSSections.ring (above k Ω) := by
  intro z q
  rw [via]
  filter_upwards [(above k Ω).isOpen.mem_nhds q] with x p
  have r := h (frame k x) p
  exact ⟨r.1.comp x (((hol k).of_le (by simp)).restrict_scalars ℝ).contDiffAt,
    r.2.comp x ((hol k).differentiable (by simp) x)⟩

theorem holOfPull {f : Ω → ℂ} (h : pull k f ∈ KSSections.ring (above k Ω)) :
    analytic f := by
  intro w p
  have a : (frame k).symm w ∈ above k Ω := by
    change Atlas.project (frame k ((frame k).symm w)) ∈ Ω
    rwa [Homeomorph.apply_symm_apply]
  have c := (h _ a).self_of_nhds
  have u : (KSSections.extend (above k Ω) (pull k f)) ∘ (frame k).symm = through f := by
    funext b
    rw [via,Function.comp_apply,Function.comp_apply,Homeomorph.apply_symm_apply]
  rw [←u]
  exact ⟨c.1.comp w (((inverseHol k).of_le (by simp)).restrict_scalars ℝ).contDiffAt,
    c.2.comp w ((inverseHol k).differentiable (by simp) w)⟩

theorem onCharts {f : Ω → ℂ} (h : analytic f) (x : D) (y : D) (p : y ∈ Ω)
    (q : y ∈ (Atlas.chart x).source) :
    ContDiffAt ℝ ∞ (through f) (Atlas.chart x y) ∧
    DifferentiableAt ℂ (through f) (Atlas.chart x y) :=
  h _ (by rwa [Atlas.returns q])

end
end KSInvariant