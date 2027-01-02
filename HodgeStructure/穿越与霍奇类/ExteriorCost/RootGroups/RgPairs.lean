import RgEdge

namespace RootGroups
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

variable (J : Submodule K (Module.End K V))
variable [NeZero (2:K)]

theorem order (v w : V) (a : B v w ≠ 0) (norm : B v v = 1)
    (symB : ∀ u z, B u z = B z u)
    (h : act J (mat B v v) (mat B v v)) (g : act J (mat B w w) (mat B w w)) :
    act J (mat B v w) (mat B w v) := by
  have d := difference B J v w a symB h g
  have t := sum_act J (plus_row B J v w norm symB h d) d
  apply cancel J _ _ 2 two_ne_zero
  rw [two_smul,two_smul]
  convert t using 1 <;> abel

theorem path_order (symB : ∀ u z, B u z = B z u)
    (S : Set V) (norm : ∀ v ∈ S, B v v = 1)
    (root : ∀ v ∈ S, act J (mat B v v) (mat B v v))
    (u v : V) (h : u ∈ S) (way : Path B S u v) :
    act J (mat B u v) (mat B v u) := by
  induction way with
  | refl => exact root _ h
  | @edge v w _ hv hw nz ih =>
    have b := order B J v w nz (norm _ hv) symB (root v hv) (root w hw)
    have t := sum_act J (bracket_act J ih b) (scale_act J (root v hv) (B w u))
    simpa only [mat_mul, norm v hv, symB u w, one_smul, sub_add_cancel] using t

end RootGroups
