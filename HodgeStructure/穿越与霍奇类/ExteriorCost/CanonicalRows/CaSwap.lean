import CaSlots
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Module.BigOperators

namespace CanonicalRows

variable {ι V A K : Type} [DecidableEq ι] [Ring A] [Field K] [Algebra K A]

theorem slots_swap (s : Finset ι) (p a : ι → A) (α : List (ι → A))
    (h : ∀ i j, p i * a j = a j * p i) :
    slots s (p :: a :: α) = slots s (a :: p :: α) := by
  have hs : ∀ i j, i ∈ s ∧ j ∈ s.erase i ↔ i ∈ s.erase j ∧ j ∈ s := by
    intro i j
    simp only [Finset.mem_erase, ne_comm (a := j) (b := i)]
    exact ⟨fun h => ⟨⟨h.2.1,h.1⟩,h.2.2⟩, fun h => ⟨h.1.2,h.1.1,h.2⟩⟩
  simp only [slots_cons, Finset.mul_sum]
  rw [Finset.sum_comm' hs]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc, h, mul_assoc,Finset.erase_right_comm]

theorem slots_point (s : Finset ι) (p : ι → A) (α : List (ι → A))
    (h : ∀ a ∈ α, ∀ i j, p i * a j = a j * p i)
    (z : ∀ a ∈ α, ∀ i, p i * a i = 0) :
    (∑ i ∈ s, p i) * slots s α = slots s (p :: α) := by
  induction α generalizing s with
  | nil => simp [slots]
  | cons a α ih =>
    rw [slots_swap _ _ _ _ (h a (by simp)),slots_cons,slots_cons,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have v : (∑ j ∈ s, p j)*a i = a i*(∑ j ∈ s.erase i, p j) := by
      rw [Finset.sum_mul,Finset.mul_sum,Finset.sum_erase s (a:=i)
        (f:=fun j => a i*p j) (by rw [← h a (by simp),z a (by simp)])]
      exact Finset.sum_congr rfl fun j _ => h a (by simp) j i
    rw [← mul_assoc,v,mul_assoc,ih]
    · exact fun b hb => h b (by simp [hb])
    · exact fun b hb => z b (by simp [hb])

end CanonicalRows
