import PivotGateSplit

namespace PivotGate

open LinearMap

variable {R : Type*} [Ring R] {e q a b : R}
variable {T : Type*} [Ring T] {ρ : R →+* T}
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {P : Module.End K V} {A : Submodule K V}

structure TraceModel (ρ : R →+* T) (P : Module.End K V) (A : Submodule K V) (q : R) where
  spec : R → Module.End K V
  inner : R → Module.End K V
  smooth : ∀ p, p*q=p → q*p=p → ρ p=0 → inner p=0
  closed : ∀ x y p, x*q=x → q*y=y → p*q=p → q*p=p →
    ∃ l r : Module.End K V, Boundary P A (spec (x*p*y) - l*inner p*r)

theorem on_good (d : TraceModel ρ P A q) {x y p : R} (hx : x*q=x) (hy : q*y=y)
    (h1 : p*q=p) (h2 : q*p=p) (h0 : ρ p=0) :
    Boundary P A (d.spec (x*p*y)) := by
  obtain ⟨l,r,hb⟩ := d.closed x y p hx hy h1 h2
  rw [d.smooth p h1 h2 h0,mul_zero,zero_mul,sub_zero] at hb
  exact hb

end PivotGate
