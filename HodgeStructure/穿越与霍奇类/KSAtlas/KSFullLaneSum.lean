import KSFullFactorsAll

namespace KSLane
open Finsupp
open scoped Matrix Manifold ContDiff
noncomputable section

variable {I J : Type} {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- The source has finite support in its sheet labels. -/
def out (F : I → A →+ B) : (I →₀ A) →+ B := liftAddHom F

def start (q : I → J) (F : I → A →+ B) : (I →₀ A) →+ (J →₀ B) :=
  out fun i => (singleAddHom (q i)).comp (F i)

def total (D : I → A →+ A) := start id D

theorem outAt (F : I → A →+ B) (i : I) (x : A) :
    out F (single i x) = F i x := liftAddHom_apply_single _ _ _

theorem startAt (q : I → J) (F : I → A →+ B) (i : I) (x : A) :
    start q F (single i x) = single (q i) (F i x) := outAt _ _ _

theorem totalAt (D : I → A →+ A) (i : I) (x : A) :
    total D (single i x) = single i (D i x) := startAt _ _ _ _

theorem composeStart (q : I → J) (F : I → A →+ B) (G : J → B →+ C) :
    (out G).comp (start q F) = out (fun i => (G (q i)).comp (F i)) := by
  apply addHom_ext
  intro i x
  rw [AddMonoidHom.comp_apply,startAt,outAt,outAt]
  rfl

theorem separate (D : I → A →+ A) (h : ∀ i x, D i (D i x)=0) (t : I →₀ A) :
    total D (total D t)=0 := by
  have v : (total D).comp (total D)=0 := by
    apply addHom_ext
    intro i x
    rw [AddMonoidHom.comp_apply,totalAt,totalAt,h,single_zero]
    rfl
  exact DFunLike.congr_fun v t

end
end KSLane