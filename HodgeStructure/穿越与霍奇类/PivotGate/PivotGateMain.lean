import PivotGateGate

namespace PivotGate

open LinearMap

variable {R : Type*} [Ring R] {e q a b : R}
variable {T : Type*} [Ring T] {ρ : R →+* T}
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {P : Module.End K V} {A : Submodule K V}

theorem recover (d : TraceModel ρ P A q) (hs : d.spec e=P) (hp : Mark P A)
    (he : e*e=e) (hq : q*q=q) (hr : ρ e=0)
    {n : ℕ} (h : (error e b q a)^n=0) : ∀ v, P v ∈ A :=
  gate d hs hp (pass ρ he hq hr h)

theorem exclude_source (d : TraceModel ρ P A q) (hs : d.spec e=P) (hp : Mark P A)
    (he : e*e=e) (hq : q*q=q) (hr : ρ e=0)
    (z : V) (hz : P z ∉ A) : ¬∃ x y : R, e=x*q*y := by
  intro hxy
  exact hz (gate d hs hp (good_source ρ hq hr hxy he) z)

theorem exclude_nil (d : TraceModel ρ P A q) (hs : d.spec e=P) (hp : Mark P A)
    (he : e*e=e) (hq : q*q=q) (hr : ρ e=0)
    (z : V) (hz : P z ∉ A) (n : ℕ) : (error e b q a)^n≠0 := by
  intro h
  exact hz (recover d hs hp he hq hr h z)

end PivotGate
