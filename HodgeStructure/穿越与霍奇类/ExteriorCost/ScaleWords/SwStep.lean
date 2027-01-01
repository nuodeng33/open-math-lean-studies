import SwSums

namespace ScaleWords

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable {F : Submodule K (Module.End K V)}
variable {S T : Set (Module.End K V)} {x y : Module.End K V}

structure Rules (S T : Set (Module.End K V)) (F : Submodule K (Module.End K V)) :
    Prop where
  init : (1:Module.End K V) ∈ F
  c : ∀ x ∈ S, ∀ y ∈ T, Commute x y
  left : SquareSpan S 1
  right : SquareSpan T 1
  step : ∀ p ∈ F, ∀ x ∈ S, ∀ y ∈ T, p * (x*y) + x*y*p ∈ F

theorem flip (r : Rules S T F) : Rules T S F := by
  refine ⟨r.init,fun y hy x hx => (r.c x hx y hy).symm,r.right,r.left,?_⟩
  intro p hp y hy x hx
  rw [← (r.c x hx y hy).eq]
  exact r.step p hp x hx y hy

theorem plus [CharZero K] (r : Rules S T F) (u : x ∈ S) (v : y ∈ T)
    {i j : ℕ} (q : x^i*y^j ∈ F) : x^(i+1)*y^(j+1) ∈ F := by
  have g := r.c x u y v
  have z : Commute (x^i*y^j) (x*y) :=
    (((Commute.refl x).pow_left i).mul_right (g.pow_left i)).mul_left
      ((g.symm.pow_left j).mul_right ((Commute.refl y).pow_left j))
  have m := equal_halves (r.step _ q x u y v) z.eq
  rw [pow_succ,pow_succ,mul_assoc,← mul_assoc x,(g.pow_right j).eq,
    mul_assoc,← mul_assoc]
  exact m

end ScaleWords
