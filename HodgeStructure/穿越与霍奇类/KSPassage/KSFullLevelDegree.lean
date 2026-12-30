import KSFullFiveAll

namespace KSLevel
open Finset
open scoped Matrix Manifold ContDiff
noncomputable section

variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
  {I J : Type} {A : ℤ → Submodule ℂ M} {B : ℤ → Submodule ℂ N}
  {C : ℤ → Submodule ℂ P} {d e : ℤ}

abbrev Weight (M : Type) [AddCommGroup M] [Module ℂ M] := ℤ → Submodule ℂ M

/-- A genuine complex-linear map on every integer degree, with the
same ambient map at every degree. -/
structure Hom (A : Weight M) (B : Weight N) (d : ℤ) (f : M →+ N) : Prop where
  scales : ∀ (r : ℂ) x, f (r • x) = r • f x
  degree : ∀ i x, x ∈ A i → f x ∈ B (i+d)

variable {f g : M →+ N} {q : N →+ P}

theorem byLinear (f : M →ₗ[ℂ] N)
    (h : ∀ i x, x ∈ A i → f x ∈ B (i+d)) :
    Hom A B d f.toAddMonoidHom := ⟨map_smul f,h⟩

theorem identity (A : Weight M) : Hom A A 0 (AddMonoidHom.id M) :=
  ⟨fun _ _ => rfl,fun _ _ h => by simpa using h⟩

theorem zero (A : Weight M) (B : Weight N) (d : ℤ) : Hom A B d 0 :=
  ⟨fun _ _ => (smul_zero _).symm,fun _ _ _ => Submodule.zero_mem _⟩

theorem Hom.equal (h : Hom A B d f) (w : d=e) : Hom A B e f := w ▸ h

theorem Hom.agrees (h : Hom A B d f) (w : ∀ x, f x=g x) : Hom A B d g :=
  AddMonoidHom.ext w ▸ h

theorem Hom.plus (h : Hom A B d f) (k : Hom A B d g) : Hom A B d (f+g) := by
  constructor
  · intro r x
    rw [AddMonoidHom.add_apply,AddMonoidHom.add_apply,h.scales,k.scales,smul_add]
  intro i x a
  exact Submodule.add_mem _ (h.degree _ _ a) (k.degree _ _ a)

theorem Hom.minus (h : Hom A B d f) : Hom A B d (-f) := by
  constructor
  · intro r x
    rw [AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,h.scales,smul_neg]
  intro i x a
  exact Submodule.neg_mem _ (h.degree _ _ a)

theorem Hom.comp (h : Hom B C e q) (k : Hom A B d f) : Hom A C (d+e) (q.comp f) := by
  constructor
  · intro r x
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,k.scales,h.scales]
  intro i x a
  rw [←add_assoc]
  exact h.degree _ _ (k.degree _ _ a)

end
end KSLevel