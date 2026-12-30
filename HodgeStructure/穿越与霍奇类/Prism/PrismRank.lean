import PrismRead
import Mathlib.Order.Lattice.Nat
namespace Sections
open Module Submodule
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {W H : Type*} [AddCommGroup W] [Module K W] [AddCommGroup H] [Module K H]
variable (b : V →ₗ[K] W →ₗ[K] H)
variable [FiniteDimensional K V] [FiniteDimensional K W]

def value (c d : ℕ) (T : Submodule K V) (S : Submodule K W) :=
    c * (finrank K V - finrank K T) + d * (finrank K W - finrank K S)

def cuts (c d : ℕ) := {n | ∃ T : Submodule K V, ∃ S : Submodule K W,
    mute b T S ∧ value c d T S=n}

def rectangular (c d : ℕ) := sInf (cuts b c d)

omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem chosen (c d : ℕ) :
    ∃ T : Submodule K V, ∃ S : Submodule K W, mute b T S ∧
    value c d T S=rectangular b c d := by
  have h : (cuts b c d).Nonempty := by
    refine ⟨_,⊥,⊥,?_,rfl⟩
    intro x hx y _
    rw [show x=0 from hx,map_zero,LinearMap.zero_apply]
  exact Nat.sInf_mem h

omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem compare (c d : ℕ) {T : Submodule K V} {S : Submodule K W} (h : mute b T S) :
    rectangular b c d ≤ value c d T S := Nat.sInf_le ⟨T,S,h,rfl⟩

theorem price (c d : ℕ) (T : Submodule K V) (S : Submodule K W) :
    c * (finrank K V + finrank K T) + d * (finrank K W + finrank K S) + value c d T S =
      2*(c * finrank K V + d * finrank K W) := by
  have ht := Nat.mul_le_mul_left c T.finrank_le
  have hs := Nat.mul_le_mul_left d S.finrank_le
  simp only [Nat.mul_add,value,Nat.mul_sub]
  omega

end
end Sections
