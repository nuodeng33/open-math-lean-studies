import SwTransfer

namespace ScaleWords

variable {K V H : Type} [Field K] [AddCommGroup V] [Module K V]
variable [AddCommGroup H] [Module K H]
variable {b : H →ₗ[K] V} {t : V →ₗ[K] H}
variable {a x y u v : Module.End K V}
variable {A M N : Module.End K H}
variable {L : Submodule K (Module.End K H)}

inductive FromMarks (b : H →ₗ[K] V) (t : V →ₗ[K] H)
    (L : Submodule K (Module.End K H)) : Module.End K V → Prop
  | event {a x y u v : Module.End K V} {A : Module.End K H}
      {J : V →ₗ[K] H} {D : H →ₗ[K] V}
      (lift_a : Along b t L a) (h : Pure a 1 x) (k : Pure a 1 y)
      (u₁ : Tail x u) (v₁ : Tail y v)
      (c : Meeting b t J D (x+u) (y+v))
      (m : Tail (J.comp D) A) (hit : J.comp D+A ∈ L) : FromMarks b t L (x*y)
  | zero : FromMarks b t L 0
  | add {x y : Module.End K V} (p : FromMarks b t L x) (q : FromMarks b t L y) :
      FromMarks b t L (x+y)
  | scale {x : Module.End K V} (c : K) (p : FromMarks b t L x) :
      FromMarks b t L (c • x)
  | orbit {x a : Module.End K V} (h : Along b t L a) (p : FromMarks b t L x) :
      FromMarks b t L (ad a x)

theorem generated [CharZero K] (br : Bracket L) (h : FromMarks b t L x) :
    x ∈ enters b t L := by
  induction h with
  | event d q r u v c m p => exact collides br d q r u v c m p
  | zero => exact (enters b t L).zero_mem
  | add _ _ hl hr => exact (enters b t L).add_mem hl hr
  | scale c _ h => exact (enters b t L).smul_mem c h
  | orbit d _ h => exact transfer_ad br d _ h

end ScaleWords
