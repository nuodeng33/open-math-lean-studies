import SwLocal

namespace ScaleWords

variable {K V H : Type} [Field K] [AddCommGroup V] [Module K V]
variable [AddCommGroup H] [Module K H]
variable {b : H →ₗ[K] V} {t : V →ₗ[K] H}
variable {a x y u v : Module.End K V}
variable {A M N : Module.End K H}
variable {L : Submodule K (Module.End K H)}

def Bracket (L : Submodule K (Module.End K H)) :=
  ∀ M ∈ L, ∀ A ∈ L, ad M A ∈ L

theorem vanish (s : ∀ v, b (t v) = 0) (x y : Module.End K V) :
    up b t x * up b t y = 0 := by
  ext h
  change up b t x (up b t y h) = 0
  rw [up_apply,up_apply,s,map_zero,map_zero]

theorem wedge (x y : Module.End K V) (A : Module.End K H) :
    up b t x * A * up b t y = up b t (x*down b t A*y) := rfl

theorem expand (s : ∀ v, b (t v) = 0) (x y : Module.End K V) (A : Module.End K H) :
    ad (up b t x) (ad A (up b t y)) =
      up b t (x*down b t A*y + y*down b t A*x) := by
  rw [ad_apply,ad_apply,mul_sub,sub_mul,← mul_assoc (up b t x) (up b t y),
    mul_assoc A,vanish s x y,vanish s y x,zero_mul,mul_zero,sub_zero,
    zero_sub,sub_neg_eq_add,← mul_assoc,wedge,wedge,map_add]

end ScaleWords
