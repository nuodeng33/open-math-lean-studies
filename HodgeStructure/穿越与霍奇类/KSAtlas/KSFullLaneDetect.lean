import KSFullLaneHomotopy

namespace KSLane
open Finsupp
open scoped Matrix Manifold ContDiff
noncomputable section

variable {I J : Type} {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

def null (D : A →+ A) (E : B →+ B) (F : A →+ B) :=
  ∃ H : A →+ B, ∀ x, F x = E (H x) + H (D x)

theorem outTest (D : I → A →+ A) (E : B →+ B) (F : I → A →+ B) :
    null (total D) E (out F) ↔ ∀ i, null (D i) E (F i) := by
  constructor
  · rintro ⟨H,h⟩ i
    refine ⟨H.comp (singleAddHom i),fun x => ?_⟩
    have r := h (single i x)
    rw [outAt,totalAt] at r
    exact r
  intro t
  choose H h using t
  have q : out F = E.comp (out H)+(out H).comp (total D) := by
    apply addHom_ext
    intro i x
    rw [AddMonoidHom.add_apply,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
      totalAt,outAt,outAt,outAt]
    exact h i x
  exact ⟨out H,fun x => DFunLike.congr_fun q x⟩

theorem intoTest (D : A →+ A) (E : I → B →+ B) (F : I → A →+ B) :
    null D (product E) (into F) ↔ ∀ i, null D (E i) (F i) := by
  constructor
  · rintro ⟨H,h⟩ i
    let t : (I → B) →+ B := ⟨⟨fun w => w i,rfl⟩,fun _ _ => rfl⟩
    exact ⟨t.comp H,fun x => congrFun (h x) i⟩
  intro t
  choose H h using t
  exact ⟨into H,fun x => funext fun i => h i x⟩

theorem matrixTest (D : I → A →+ A) (E : J → B →+ B) (F : I → J → A →+ B) :
    null (total D) (product E) (matrix F) ↔ ∀ i j, null (D i) (E j) (F i j) := by
  rw [matrix,intoTest]
  constructor
  · exact fun h i j => (outTest _ _ _).mp (h j) i
  exact fun h j => (outTest _ _ _).mpr fun i => h i j

end
end KSLane