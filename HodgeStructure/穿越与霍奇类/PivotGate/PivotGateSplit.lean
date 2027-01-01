import PivotGateBound

namespace PivotGate

open LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {P : Module.End K V} {A : Submodule K V}

variable {D U : Type*} [AddCommGroup D] [Module K D] [AddCommGroup U] [Module K U]

theorem via (g : D →ₗ[K] V) (i : U →ₗ[K] V) (t : V →ₗ[K] D) (s : V →ₗ[K] U)
    (hg : ∀ z, g z ∈ A) (hi : P.comp i = 0) :
    Boundary P A (g.comp t + i.comp s) := by
  refine ⟨_,_,rfl,fun v => hg (t v),?_⟩
  change P.comp (i.comp s) = 0
  rw [← LinearMap.comp_assoc,hi,LinearMap.zero_comp]

theorem entire (hp : Mark P A) (hb : Boundary P A P) :
    ∀ v, P v ∈ A := by
  intro v
  have h := boundary_acts hp hb v
  rw [← mul_apply_eq_comp P P,hp.idem] at h
  exact h

end PivotGate
