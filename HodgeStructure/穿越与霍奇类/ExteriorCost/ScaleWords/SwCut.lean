import SwHigh

namespace ScaleWords

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable {a x y z : Module.End K V} {i j m n : ℕ}
variable {D : Submodule K (Module.End K V)}
variable {F G : Module.End K (Module.End K V)}

structure Filtered (a : Module.End K V) (D : Submodule K (Module.End K V))
    (F : Module.End K (Module.End K V)) : Prop where
  keeps : ∀ z, Pure a 2 z → F z = z
  sends : ∀ z ∈ D, F z ∈ D
  central : ∀ G : Module.End K (Module.End K V), G * ad a = ad a * G → F*G = G*F

theorem filters_comm (u : Filtered a D F) (v : Filtered a D G) : F*G=G*F :=
  u.central G (v.central (ad a) rfl)

theorem filters_mul (u : Filtered a D F) (v : Filtered a D G) : Filtered a D (F*G) := by
  refine ⟨?_,fun z hz => u.sends _ (v.sends z hz),?_⟩
  · intro z hz
    change F (G z) = z
    rw [v.keeps z hz,u.keeps z hz]
  · intro T p
    rw [mul_assoc,v.central _ p,← mul_assoc,u.central _ p,mul_assoc]

theorem filters_one (a : Module.End K V) (D : Submodule K (Module.End K V)) :
    Filtered a D 1 :=
  ⟨fun _ _ => rfl,fun _ h => h,fun A _ => by rw [one_mul,mul_one]⟩

end ScaleWords
