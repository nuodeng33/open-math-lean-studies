import CarryJoint
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

namespace KSFinal
noncomputable section
namespace ArtinJets
open Module Sections

open scoped Classical
variable {K V B : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup B] [Module K B]

def forms (K V : Type) [Field K] [AddCommGroup V] [Module K V] :
    Submodule K (V →ₗ[K] V →ₗ[K] K) where
  carrier := {b | ∀ x y, b x y=b y x}
  add_mem' := fun {_ _} hb hc x y => congrArg₂ (·+·) (hb x y) (hc x y)
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun a _ hb x y => congrArg (fun z : K => a*z) (hb x y)

instance formsGroup : AddCommGroup (forms K V) :=
  @Submodule.addCommGroup K (V→ₗ[K]V→ₗ[K]K) _ _ _ (forms K V)

abbrev Quad (K V : Type) [Field K] [AddCommGroup V] [Module K V] :=
  Dual K (forms K V)

/-- Multiplication of two first-order directions, evaluated against
    arbitrary symmetric bilinear functionals on the quadratic part. -/
def times (K : Type) [Field K] {V : Type} [AddCommGroup V] [Module K V] (x y : V) :
    Quad K V where
  toFun b := b.val x y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem times_comm (x y : V) : times K x y=times K y x := by
  ext b
  exact b.property x y

def square (f : Dual K V) : forms K V :=
  ⟨f.smulRight f,fun x y => mul_comm (f x) (f y)⟩

theorem rank_one (f : Dual K V) (x y : V) : times K x y (square f)=f x*f y := rfl

theorem detects {x y : V} (hx : x≠0) (hy : y≠0) :
    ∃ f : Dual K V, f x≠0 ∧ f y≠0 := by
  obtain ⟨f,hf⟩ := Projective.exists_dual_ne_zero K hx
  obtain ⟨g,hg⟩ := Projective.exists_dual_ne_zero K hy
  by_cases hf' : f y=0
  · by_cases hg' : g x=0
    · exact ⟨f+g,by simpa [hg'] using hf,by simpa [hf'] using hg⟩
    exact ⟨g,hg',hg⟩
  exact ⟨f,hf,hf'⟩

theorem times_zero {x y : V} : times K x y=0 ↔ x=0 ∨ y=0 := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨f,hx,hy⟩ := detects (K:=K) hn.1 hn.2
    apply mul_ne_zero hx hy
    rw [← rank_one,h]
    rfl
  rintro (rfl|rfl)
  · ext b
    change b.val 0 _=0
    simp
  ext b
  change b.val _ 0=0
  simp

end ArtinJets
end
end KSFinal
