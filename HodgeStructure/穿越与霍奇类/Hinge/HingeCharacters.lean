import HingeSupply
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Tactic.Ring

namespace Hinge

variable {G I : Type*} [MulOneClass G] [Fintype I]

def includeOne (f : I → G →* ℤ) (i : Option I) := i.elim 1 f

omit [Fintype I] in
theorem distinct {f : I → G →* ℤ} (hi : Function.Injective f) (h : ∀ i, f i ≠ 1) :
    Function.Injective (includeOne f) := by
  intro i j e
  cases i <;> cases j <;> simp [includeOne] at e ⊢
  · exact (h _ e.symm).elim
  · exact (h _ e).elim
  · exact hi e

theorem split {f : I → G →* ℤ} (hi : Function.Injective f) (h : ∀ i, f i ≠ 1)
    (a : I → ℤ) (c : ℤ) (H : ∀ g, c + ∑ i, a i * f i g = 0) :
    c=0 ∧ ∀ i, a i=0 := by
  have li := (linearIndependent_monoidHom G ℤ).comp _ (distinct hi h)
  let z : Option I → ℤ := fun i => i.elim c a
  have t : ∑ i, z i • (includeOne f i : G → ℤ) = 0 := by
    ext g
    rw [Fintype.sum_option,Pi.add_apply,Finset.sum_apply]
    simpa [z,includeOne] using H g
  have u := Fintype.linearIndependent_iff.mp li z t
  exact ⟨u none,fun i => u (some i)⟩

theorem pairs {f : I → G →* ℤ} (hi : Function.Injective f) (h : ∀ i, f i ≠ 1)
    (l r : I → ℤ) (c : ℤ)
    (H : ∀ g, c + ∑ i, (l i * (1+f i g) + r i * (1-f i g)) = 0) :
    c + ∑ i, (l i+r i) = 0 ∧ ∀ i, l i=r i := by
  have e : ∀ g, (c + ∑ i, (l i+r i)) + ∑ i, (l i-r i) * f i g = 0 := by
    intro g
    rw [add_assoc,←Finset.sum_add_distrib,←H g]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  obtain ⟨a,b⟩ := split hi h (fun i => l i-r i) _ e
  exact ⟨a,fun i => sub_eq_zero.mp (b i)⟩

end Hinge
