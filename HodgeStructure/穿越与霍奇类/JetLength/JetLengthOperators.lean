import JetLengthAssociative

namespace JetLength

open Finset
variable {K B I J : Type} [Field K] [DecidableEq I]

theorem blend_add (f g h : Faces B I K) :
    blend f (g + h) = blend f g + blend f h := by
  ext b S
  simp [blend,mul_add,sum_add_distrib]

theorem blend_scal (f g : Faces B I K) (c : K) :
    blend f (c • g) = c • blend f g := by
  ext b S
  simp [blend,mul_sum,mul_left_comm]

theorem blend_zero (f : Faces B I K) : blend f 0 = 0 := by
  ext b S
  simp [blend]

def left : Faces B I K →ₗ[K] Module.End K (Faces B I K) where
  toFun f := {
    toFun := blend f
    map_add' := blend_add f
    map_smul' := fun c g => blend_scal f g c }
  map_add' f g := by
    apply LinearMap.ext
    intro h
    change blend (f+g) h = blend f h + blend g h
    rw [blend_swap, blend_add, blend_swap h f, blend_swap h g]
  map_smul' c f := by
    apply LinearMap.ext
    intro h
    change blend (c • f) h = c • blend f h
    rw [blend_swap,blend_scal,blend_swap]

theorem left_mul (f g : Faces B I K) :
    left (blend f g) = left f * left g :=
  LinearMap.ext (blend_three f g)

theorem left_vacuum : left (vacuum : Faces B I K) = 1 :=
  LinearMap.ext vacuum_blend

theorem left_recovers (f : Faces B I K) : left f vacuum = f :=
  (blend_swap f _).trans (vacuum_blend f)

theorem left_injective :
    Function.Injective (left : Faces B I K →ₗ[K] Module.End K (Faces B I K)) := by
  intro f g he
  rw [← left_recovers f, he, left_recovers]

end JetLength
