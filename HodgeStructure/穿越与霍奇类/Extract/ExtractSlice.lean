import ExtractProject

open Module
open scoped Classical
noncomputable section
namespace Extract

variable {K T V : Type*} [Field K] [AddCommGroup T] [Module K T]
  [AddCommGroup V] [Module K V]

variable {E : Type*} [AddCommGroup E] [Module K E]


theorem split (B : V → V → K) (P R : End K V)
    (sep : ∀ x, B x x = 0 → x = 0)
    (left : ∀ x y z, B (x-y) z = B x z - B y z)
    (right : ∀ x y z, B x (y-z) = B x y - B x z)
    (p : orthogonal B P) (r : orthogonal B R)
    (sub : ∀ x, P (R x) = R x)
    (pair : E → E → K) (A : End K E) (a : orthogonal pair A)
    (J : E →ₗ[K] V)
    (base : ∀ v, P (J (A v)) = R (J v))
    (slice : ∀ v, ∃ z, A z = z ∧ ∀ w, B (P (J v)) (J w) = pair z w)
    (v : E) :
    P (J v) = R (J v) := by
  obtain ⟨z,hz,e⟩ := slice v
  apply coincide B P R sep left right p r sub
  calc
    B (P (J v)) (J v) = pair z v := e v
    _ = pair z (A v) := by rw [← a.2, hz]
    _ = B (P (J v)) (J (A v)) := (e _).symm
    _ = B (R (J v)) (J v) := by rw [p.2,base,r.2]

end Extract
end
