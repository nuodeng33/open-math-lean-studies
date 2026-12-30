import ExtractSource

open Module
open scoped Classical
noncomputable section
namespace Extract

variable {K T V : Type*} [Field K] [AddCommGroup T] [Module K T]
  [AddCommGroup V] [Module K V]


def orthogonal (B : V → V → K) (P : End K V) : Prop :=
  (∀ x, P (P x) = P x) ∧ ∀ x y, B (P x) y = B x (P y)

theorem coincide (B : V → V → K) (P R : End K V)
    (sep : ∀ x, B x x = 0 → x = 0)
    (left : ∀ x y z, B (x-y) z = B x z - B y z)
    (right : ∀ x y z, B x (y-z) = B x y - B x z)
    (p : orthogonal B P) (r : orthogonal B R)
    (sub : ∀ x, P (R x) = R x) (x : V)
    (e : B (P x) x = B (R x) x) :
    P x = R x := by
  apply sub_eq_zero.mp
  apply sep
  rw [left,right,right,p.2 x (P x),p.1,p.2 x (R x),sub,← p.2 (R x) x,sub,
      r.2 x (R x),r.1,← p.2,← r.2,e]
  simp

end Extract
end
