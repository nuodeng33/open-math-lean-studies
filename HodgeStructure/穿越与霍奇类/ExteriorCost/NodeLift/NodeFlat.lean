import NodeKernel

open Matrix
namespace NodeLift
variable {R ι A B C : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [DecidableEq ι] [Fintype ι]

theorem lift_det [IsReduced B] (q : R →+* A) (π : R →+* B)
    (ρ : R →+* C) (hr : Function.Surjective ρ)
    (e g : R) (he : e*e=0)
    (cancel : ∀ a : R, q (e*a) = 0 → π a = 0)
    (ann : ∀ a : R, ρ a = 0 → e*a = 0)
    (X Y : Matrix ι ι R) (h : q (X.det + e*g) = 0)
    (ha : q.mapMatrix (X.adjugate + e • Y) = 0)
    (hJ : ∀ a : R, π a = 0 →
      ρ a ∈ Submodule.span C (cofactors (ρ.mapMatrix X) 1)) :
    ∃ H : Matrix ι ι R, (X + e • H).det = X.det + e*g := by
  apply repair q π e g he cancel X Y h ha
  exact fun a h => lift_trace ρ hr e ann X a (hJ _ h)

end NodeLift
