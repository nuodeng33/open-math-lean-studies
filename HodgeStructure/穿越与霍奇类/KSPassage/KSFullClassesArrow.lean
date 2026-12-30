import KSFullClassesComplex

namespace KSClasses
open KSLevel
open scoped Matrix Manifold ContDiff
noncomputable section

variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
    {A : Weight M} {B : Weight N} {C : Weight P}
    {D : M →+ M} {E : N →+ N} {L : P →+ P}
    (a : KSLevel.Complex A D) (b : KSLevel.Complex B E) (c : KSLevel.Complex C L)

structure Arrow (A : Weight M) (B : Weight N)
    (D : M →+ M) (E : N →+ N) (f : M →+ N) : Prop where
  grade : Hom A B 1 f
  odd : KSLane.signed D E f

variable {f : M →+ N} (u : Arrow A B D E f)

def sends (i : ℤ) : cycles a i →ₗ[ℂ] cycles b (i+1) where
  toFun x := ⟨f x.val,u.grade.degree _ _ x.property.1,by
    have h := u.odd x.val
    rw [x.property.2,map_zero,add_zero] at h
    exact h⟩
  map_add' _ _ := Subtype.ext (map_add f _ _)
  map_smul' _ _ := Subtype.ext (u.grade.scales _ _)

theorem sendsBoundaries (i : ℤ) :
    boundaries a i ≤ Submodule.comap (sends a b u i) (boundaries b (i+1)) := by
  intro x v
  obtain ⟨y,h,r⟩ := (exactAt a i x).mp v
  apply (exactAt b _ _).mpr
  have w := u.grade.degree _ _ h
  rw [sub_add_cancel] at w
  refine ⟨-f y,?_,?_⟩
  · rw [add_sub_cancel_right]
    exact Submodule.neg_mem _ w
  change E (-f y)=f x.val
  rw [map_neg,←r]
  exact (eq_neg_of_add_eq_zero_right (u.odd y)).symm

def induced (i : ℤ) : H a i →ₗ[ℂ] H b (i+1) :=
  (boundaries a i).mapQ (boundaries b (i+1)) (sends a b u i)
    (sendsBoundaries a b u i)

theorem computed (i : ℤ) (x : cycles a i) :
    induced a b u i (cls a i x) = cls b (i+1) (sends a b u i x) := rfl

end
end KSClasses