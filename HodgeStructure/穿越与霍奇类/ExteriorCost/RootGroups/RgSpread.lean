import RgPairs

namespace RootGroups
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

variable (J : Submodule K (Module.End K V))

theorem spread [NeZero (2:K)] (symB : ∀ u z, B u z = B z u)
    (S : Set V) (norm : ∀ v ∈ S, B v v = 1)
    (conn : Connected B S) (span : Submodule.span K S = ⊤)
    (sk : ∀ X ∈ J, Preserves B X)
    (stay : ∀ v ∈ S, ∀ X ∈ J, mirror B v * X * mirror B v ∈ J)
    (u v : V) : act J (mat B u v) (mat B v u) := by
  refine across B span (act J) (trivial_act J) ?_ ?_ ?_ u v
  · exact fun _ _ _ _ h g => sum_act J h g
  · exact fun c _ _ h => scale_act J h c
  · intro x hx y hy
    exact path_order B J symB S norm
      (fun w hw => mirror_act B symB J w sk (stay w hw)) x y hx (conn x hx y hy)

theorem give_row
    (X : Module.End K V) (sk : Preserves B X) (u v : V) :
    mat B u v * X + X * mat B v u =
      mat B (X v) u - mat B u (X v) := by
  apply LinearMap.ext
  intro t
  simp only [LinearMap.add_apply,LinearMap.sub_apply,mul_apply_eq_comp,mat_apply,map_smul]
  have h := eq_neg_of_add_eq_zero_right (sk v t)
  rw [h,neg_smul]
  abel

end RootGroups
