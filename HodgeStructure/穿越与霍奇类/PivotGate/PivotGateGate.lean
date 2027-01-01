import PivotGateTrack

namespace PivotGate

open LinearMap

variable {R : Type*} [Ring R] {e q a b : R}
variable {T : Type*} [Ring T] {ρ : R →+* T}
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {P : Module.End K V} {A : Submodule K V}

theorem from_pass (d : TraceModel ρ P A q) (h : Pass ρ q e) :
    Boundary P A (d.spec e) := by
  obtain ⟨x,y,p,hx,hy,_,h1,h2,h0,rfl⟩ := h
  exact on_good d hx hy h1 h2 h0

theorem gate (d : TraceModel ρ P A q) (hs : d.spec e = P) (hp : Mark P A)
    (h : Pass ρ q e) : ∀ v, P v ∈ A :=
  entire hp (by have hb := from_pass d h; rw [hs] at hb; exact hb)

end PivotGate
