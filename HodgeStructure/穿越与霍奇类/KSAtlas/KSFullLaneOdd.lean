import KSFullLaneProduct

namespace KSLane
open Finsupp
open scoped Matrix Manifold ContDiff
noncomputable section

variable {I J : Type} {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

def signed (D : A →+ A) (E : B →+ B) (F : A →+ B) :=
  ∀ x, E (F x) + F (D x) = 0

theorem signStart (q : I → J) (D : I → A →+ A) (E : J → B →+ B)
    (F : I → A →+ B) (h : ∀ i, signed (D i) (E (q i)) (F i)) :
    signed (total D) (total E) (start q F) := by
  have r : (total E).comp (start q F) + (start q F).comp (total D)=0 := by
    apply addHom_ext
    intro i x
    rw [AddMonoidHom.add_apply,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,startAt,
      totalAt,totalAt,startAt,←single_add,h i x,single_zero]
    rfl
  exact fun x => DFunLike.congr_fun r x

theorem signOut (D : I → A →+ A) (E : B →+ B) (F : I → A →+ B)
    (h : ∀ i, signed (D i) E (F i)) : signed (total D) E (out F) := by
  have r : E.comp (out F) + (out F).comp (total D)=0 := by
    apply addHom_ext
    intro i x
    rw [AddMonoidHom.add_apply,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
      outAt,totalAt,outAt,h i x]
    rfl
  exact fun x => DFunLike.congr_fun r x

theorem signInto (D : A →+ A) (E : I → B →+ B) (F : I → A →+ B)
    (h : ∀ i, signed D (E i) (F i)) : signed D (product E) (into F) :=
  fun x => funext fun i => h i x

theorem signEnd (q : I → J) (D : J → A →+ A) (E : I → B →+ B)
    (F : I → A →+ B) (h : ∀ i, signed (D (q i)) (E i) (F i)) :
    signed (product D) (product E) (endAt q F) :=
  fun x => funext fun i => h i (x (q i))

end
end KSLane