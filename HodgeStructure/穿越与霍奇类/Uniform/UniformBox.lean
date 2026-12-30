import UniformFrame
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace StableFill
open Finset
noncomputable section
variable {I G : Type*} [Fintype I] [AddCommGroup G]

def allowance (b : I → ℤ) := ∑ i, (b i).natAbs

theorem enough (b : I → ℤ) (m : ℕ) (h : allowance b ≤ m) :
    ∀ i, (b i).natAbs ≤ m := by
  intro i
  exact le_trans (single_le_sum (f:=fun i => (b i).natAbs) (fun _ _ => Nat.zero_le _)
    (mem_univ i)) h

def contained (m : ℕ) (b : I → ℤ) := ∀ i, (b i).natAbs ≤ m
def allocate (m : ℕ) (q : I → ℕ) : I → ℤ := fun i => (m:ℤ)-q i

omit [Fintype I] in
theorem success (m : ℕ) (q : I → ℕ) (hq : ∀ i, q i ≤ 2*m) :
    contained m (allocate m q) := by
  intro i
  have := hq i
  unfold allocate
  omega

omit [Fintype I] in
theorem cover (m : ℕ) (b : I → ℤ) :
    contained m b ↔ ∃ q : I → ℕ, (∀ i, q i ≤ 2*m) ∧ allocate m q = b := by
  constructor
  · intro hb
    refine ⟨fun i => plus m (b i),?_,?_⟩
    · intro i
      have := (count_eq (hb i)).2.2
      change plus m (b i) ≤ 2*m
      omega
    funext i
    simp only [allocate,(count_eq (hb i)).1]
    abel
  · rintro ⟨q,hq,rfl⟩
    exact success _ _ hq

theorem exact_window (u v : I → G) (hi : Function.Injective (residue u v))
    (m : ℕ) (b : I → ℤ) :
    (∃ q : I → ℕ, (∀ i, q i ≤ 2*m) ∧ residue u v (allocate m q)=residue u v b)
       ↔ contained m b := by
  simp only [hi.eq_iff,cover]

end
end StableFill
