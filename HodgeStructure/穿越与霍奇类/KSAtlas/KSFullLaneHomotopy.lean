import KSFullLaneOdd

namespace KSLane
open Finsupp
open scoped Matrix Manifold ContDiff
noncomputable section

variable {I J : Type} {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

def between (D : A →+ A) (E : B →+ B) (F G H : A →+ B) :=
  ∀ x, E (H x) + H (D x) = F x - G x

theorem outEqual (D : I → A →+ A) (E : B →+ B) (F G H : I → A →+ B)
    (h : ∀ i, between (D i) E (F i) (G i) (H i)) :
    between (total D) E (out F) (out G) (out H) := by
  have r : E.comp (out H) + (out H).comp (total D) = out F - out G := by
    apply addHom_ext
    intro i x
    rw [AddMonoidHom.add_apply,AddMonoidHom.sub_apply,AddMonoidHom.comp_apply,
      AddMonoidHom.comp_apply,totalAt,outAt,outAt,outAt,outAt,h i x]
  exact fun x => DFunLike.congr_fun r x

theorem intoEqual (D : A →+ A) (E : I → B →+ B) (F G H : I → A →+ B)
    (h : ∀ i, between D (E i) (F i) (G i) (H i)) :
    between D (product E) (into F) (into G) (into H) :=
  fun x => funext fun i => h i x

theorem matrixEqual (D : I → A →+ A) (E : J → B →+ B) (F G H : I → J → A →+ B)
    (h : ∀ i j, between (D i) (E j) (F i j) (G i j) (H i j)) :
    between (total D) (product E) (matrix F) (matrix G) (matrix H) :=
  intoEqual _ _ _ _ _ fun j => outEqual _ _ _ _ _ fun i => h i j

end
end KSLane