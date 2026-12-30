import BeamCut
import Mathlib.Algebra.BigOperators.Fin
namespace Sections
open Module Submodule
noncomputable section
variable (k : Type*) [Field k] {A : Type*} [CommRing A] [Algebra k A]
    [FiniteDimensional k A] {d : ℕ}

def frontA (A : Type*) [CommRing A] (d : ℕ) : (Fin (d+1) → A) →ₗ[A] A :=
  LinearMap.proj 0

def restA (A : Type*) [CommRing A] (d : ℕ) : (Fin (d+1) → A) →ₗ[A] (Fin d → A) :=
  LinearMap.pi fun i => LinearMap.proj i.succ

theorem front_rest (x : Fin (d+1) → A) (hf : frontA A d x=0) (hg : restA A d x=0) :
    x=0 := by
  ext i
  cases i using Fin.cases with
  | zero => exact hf
  | succ j => exact congrFun hg j

def vanish (P Q : Submodule A (Fin d → A)) :=
  ∀ x ∈ P, ∀ y ∈ Q, (∑ i, x i * y i) = 0

def leftTerms (P : Submodule A (Fin (d+1) → A)) : Ideal A :=
  P.map (frontA A d)

def rightTerms (Q : Submodule A (Fin (d+1) → A)) : Ideal A :=
  (Q ⊓ LinearMap.ker (restA A d) : Submodule A (Fin (d+1) → A)).map (frontA A d)

def leftTail (P : Submodule A (Fin (d+1) → A)) :=
  (P ⊓ LinearMap.ker (frontA A d) : Submodule A (Fin (d+1) → A)).map (restA A d)

theorem opposed {P Q : Submodule A (Fin (d+1) → A)} (h : vanish P Q) :
    ∀ a ∈ leftTerms P, ∀ b ∈ rightTerms Q, a*b=0 := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,⟨hy,h0⟩,rfl⟩
  have he := h _ hx _ hy
  rw [Fin.sum_univ_succ] at he
  have hh : ∀ j : Fin d, y j.succ=0 := fun j => congrFun
    (show restA A d y = 0 from h0) j
  simp only [hh,mul_zero,Finset.sum_const_zero,add_zero] at he
  exact he

theorem tail_zero {P Q : Submodule A (Fin (d+1) → A)} (h : vanish P Q) :
    vanish (leftTail P) (Q.map (restA A d)) := by
  rintro _ ⟨x,⟨hx,h0⟩,rfl⟩ _ ⟨y,hy,rfl⟩
  have he := h _ hx _ hy
  rw [Fin.sum_univ_succ, show x 0=0 from h0,zero_mul,zero_add] at he
  exact he

end
end Sections
