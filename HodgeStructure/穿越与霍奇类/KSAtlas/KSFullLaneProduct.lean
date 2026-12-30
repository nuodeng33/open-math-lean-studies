import KSFullLaneSum

namespace KSLane
open Finsupp
open scoped Matrix Manifold ContDiff
noncomputable section

variable {I J : Type} {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- The target allows all sheet labels. -/
def into (G : I → A →+ B) : A →+ (I → B) where
  toFun x i := G i x
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

def endAt (q : I → J) (G : I → A →+ B) : (J → A) →+ (I → B) where
  toFun x i := G i (x (q i))
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

def product (D : I → A →+ A) := endAt id D

theorem intoAt (F : I → A →+ B) (i : I) (x : A) :
    into F x i=F i x := rfl

theorem endValue (q : I → J) (F : I → A →+ B) (i : I) (x : J → A) :
    endAt q F x i=F i (x (q i)) := rfl

theorem productAt (D : I → A →+ A) (i : I) (x : I → A) :
    product D x i=D i (x i) := rfl

theorem composeEnd (q : I → J) (F : J → A →+ B) (G : I → B →+ C) :
    (endAt q G).comp (into F) = into (fun i => (G i).comp (F (q i))) := by
  apply AddMonoidHom.ext
  intro x
  rfl

theorem coordinate (D : I → A →+ A) (h : ∀ i x, D i (D i x)=0) (t : I → A) :
    product D (product D t)=0 :=
  funext fun i => h i (t i)

def matrix (F : I → J → A →+ B) :=
  into (fun j => out (fun i => F i j))

theorem matrixAt (F : I → J → A →+ B) (i : I) (j : J) (x : A) :
    matrix F (single i x) j = F i j x := outAt (fun k => F k j) i x

theorem composeMiddle (F : I → A →+ B) (G : J → B →+ C) :
    (into G).comp (out F) = matrix (fun i j => (G j).comp (F i)) := by
  apply addHom_ext
  intro i x
  funext j
  rw [AddMonoidHom.comp_apply,outAt,intoAt,matrixAt]
  rfl

end
end KSLane