import RgReflect

namespace RootGroups
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

variable (J : Submodule K (Module.End K V))

theorem cancel (A C : Module.End K V) (t : K) (ht : t ≠ 0)
    (h : act J (t • A) (t • C)) : act J A C := by
  have a := scale_act J h t⁻¹
  rwa [inv_smul_smul₀ ht,inv_smul_smul₀ ht] at a

theorem difference (v w : V) (a : B v w ≠ 0)
    (symB : ∀ u z, B u z = B z u)
    (h : act J (mat B v v) (mat B v v)) (g : act J (mat B w w) (mat B w w)) :
    act J (mat B v w - mat B w v) (mat B w v - mat B v w) := by
  have t := bracket_act J h g
  rw [mat_mul,mat_mul,symB w v,← smul_sub,← smul_sub] at t
  exact cancel J _ _ _ a t

theorem plus_row (v w : V) (norm : B v v = 1)
    (symB : ∀ u z, B u z = B z u)
    (h : act J (mat B v v) (mat B v v))
    (d : act J (mat B v w - mat B w v) (mat B w v - mat B v w)) :
    act J (mat B v w + mat B w v) (mat B v w + mat B w v) := by
  have t := sum_act J (bracket_act J h d) (scale_act J h (B v w+B v w))
  simp only [mul_sub, sub_mul,mat_mul,norm,one_smul, symB w v,add_smul] at t
  convert t using 1 <;> abel

end RootGroups
