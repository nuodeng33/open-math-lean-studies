import NodeCofactor

open Matrix
namespace NodeLift
variable {R ι A B : Type*} [CommRing R] [CommRing A] [CommRing B]
  [DecidableEq ι] [Fintype ι]

theorem repair [IsReduced B] (q : R →+* A) (π : R →+* B)
    (e g : R) (he : e*e=0) (cancel : ∀ a : R, q (e*a) = 0 → π a = 0)
    (X Y : Matrix ι ι R) (h : q (X.det + e*g) = 0)
    (ha : q.mapMatrix (X.adjugate + e • Y) = 0)
    (hJ : ∀ a : R, π a = 0 → e*a ∈ Submodule.span R (cofactors X e)) :
    ∃ H : Matrix ι ι R, (X + e • H).det = X.det + e*g := by
  obtain ⟨H,hH⟩ := span_trace X e _ (hJ g (eliminate q π e g he cancel X Y h ha))
  exact ⟨H,by rw [det_shift e he,hH]⟩

end NodeLift
