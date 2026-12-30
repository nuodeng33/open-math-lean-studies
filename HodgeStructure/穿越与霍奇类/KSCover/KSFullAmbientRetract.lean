import KSFullAmbientStep

namespace KSAmbient
open KSLocal KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

variable {R S M N P Q : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module S P] [AddCommGroup Q] [Module S Q]
variable [Algebra R S] [Module R P] [Module R Q]
    [IsScalarTower R S P] [IsScalarTower R S Q]

namespace Step

theorem appendClosed (B : Step S P Q) (h : B.closed) (f : S × S) :
    (append f B).closed := by
  intro x
  have a (y : P) : B.e (B.a y) = -B.a (B.d y) := eq_neg_of_add_eq_zero_left (h y)
  funext i
  fin_cases i <;> simp [append,differentialAt,arrowAt,a] <;> abel

def tests (ρ : S →ₐ[R] R) (A : Step R M N) (B : Step S P Q) : Prop :=
  ∃ (i : M →ₗ[R] P) (j : Q →ₗ[R] N),
    (∀ x, i (A.d x) = B.d (i x)) ∧
    (∀ x, j (B.e x) = A.e (j x)) ∧
    (∀ x, j (B.a (i x)) = A.a x) ∧
    (∀ c : S, ∀ x, j (c • x) = (ρ c) • j x)

theorem testLive {ρ : S →ₐ[R] R} {A : Step R M N} {B : Step S P Q}
    (h : A.live) (t : tests ρ A B) : B.live := by
  obtain ⟨i,j,g,f,b,_⟩ := t
  rintro ⟨H,e⟩
  refine h ⟨j.comp ((H.restrictScalars R).comp i),fun x => ?_⟩
  change A.a x = A.e (j (H (i x))) - j (H (i (A.d x)))
  rw [←b,e,map_sub,f,g]

def topIn (i : M →ₗ[R] P) : M →ₗ[R] Box P where
  toFun x := bottom (i x)
  map_add' := by intros;rw [map_add,badd]
  map_smul' := by intros;rw [map_smul,bscale,RingHom.id_apply]

def topOut (j : Q →ₗ[R] N) : Box Q →ₗ[R] N := j.comp (LinearMap.proj 3)

omit [IsScalarTower R S P] [IsScalarTower R S Q] in
theorem testNext {ρ : S →ₐ[R] R} {A : Step R M N} {B : Step S P Q}
    (t : tests ρ A B) (f : S × S) (f₁ : ρ f.1 = 0) (f₂ : ρ f.2 = 0) :
    tests ρ A.flip (append f B) := by
  obtain ⟨i,j,g,u,b,c⟩ := t
  refine ⟨topIn i,topOut j,?_,?_,?_,fun a x => c a (x 3)⟩
  · intro x
    funext k
    fin_cases k <;> simp [topIn,bottom,flip,append,differentialAt,g]
  · intro x
    change j (f.1 • x 1 + f.2 • x 2 - B.e (x 3)) = -A.e (j (x 3))
    rw [map_sub,map_add,c,c,f₁,f₂,zero_smul,zero_smul,zero_add,zero_sub,u]
  intro x
  change j (-B.a (i x)) = -A.a x
  rw [map_neg,b]

end Step

end
end KSAmbient