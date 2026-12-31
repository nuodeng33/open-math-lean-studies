import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Triangular readouts and integral descending relations. The coefficient
ring need not be a field. In the application it is Z/N.
-/
namespace PFBridge

variable {I R B C : Type} [CommRing R]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]

theorem interpolate (w : I → ℕ) (x : I → B) (y : I → C) (read : I → B →ₗ[R] R)
    (J : Finset I)
    (diag : ∀ i ∈ J, read i (x i) = 1)
    (zero : ∀ i ∈ J, ∀ j ∈ J, j ≠ i → w j ≤ w i → read i (x j) = 0) :
    ∃ f : B →ₗ[R] C, ∀ i ∈ J, f (x i) = y i := by
  classical
  induction J using Finset.induction_on_max_value w with
  | empty => exact ⟨0,fun _ h => False.elim ((Finset.notMem_empty _) h)⟩
  | insert i J h max ih =>
    obtain ⟨f,hf⟩ := ih
      (fun j hj => diag j (Finset.mem_insert_of_mem hj))
      (fun j hj k hk => zero j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
    refine ⟨f + (read i).smulRight (y i - f (x i)), ?_⟩
    intro j hyes
    have hi := Finset.mem_insert_self i J
    rcases Finset.mem_insert.mp hyes with rfl | hj
    · rw [LinearMap.add_apply, LinearMap.smulRight_apply, diag _ hi, one_smul,
         add_comm, sub_add_cancel]
    · have ne : j ≠ i := by intro e; exact h (e ▸ hj)
      rw [LinearMap.add_apply, LinearMap.smulRight_apply, zero i hi j
        (Finset.mem_insert_of_mem hj) ne (max j hj), zero_smul, add_zero, hf j hj]

theorem descend (w : I → ℕ) (x : I → B) (y : I → C)
    (J : Finset I) (f : B →ₗ[R] C) (fit : ∀ i ∈ J, f (x i) = y i)
    (lower : ∀ i ∉ J, ∃ (s : Finset I) (c : I → R),
      (∀ j ∈ s, w j < w i) ∧ x i = ∑ j ∈ s, c j • x j ∧ y i = ∑ j ∈ s, c j • y j) :
    ∀ i, f (x i) = y i := by
  intro i
  induction i using (measure w).wf.induction with
  | h i ih =>
    by_cases hi : i ∈ J
    · exact fit i hi
    · obtain ⟨s,c,less,hx,hy⟩ := lower i hi
      rw [hx,hy,map_sum]
      exact Finset.sum_congr rfl fun j hj => by rw [map_smul,ih j (less j hj)]

theorem straightening (w : I → ℕ) (x : I → B) (y : I → C) (read : I → B →ₗ[R] R)
    (J : Finset I)
    (diag : ∀ i ∈ J, read i (x i) = 1)
    (zero : ∀ i ∈ J, ∀ j ∈ J, j ≠ i → w j ≤ w i → read i (x j) = 0)
    (lower : ∀ i ∉ J, ∃ (s : Finset I) (c : I → R),
      (∀ j ∈ s, w j < w i) ∧ x i = ∑ j ∈ s, c j • x j ∧ y i = ∑ j ∈ s, c j • y j)
    (a : I → R) (S : Finset I) (h : (∑ j ∈ S, a j • x j) = 0) :
    (∑ j ∈ S, a j • y j) = 0 := by
  obtain ⟨f,hf⟩ := interpolate w x y read J diag zero
  have z := descend w x y J f hf lower
  have p := congrArg f h
  rw [map_zero,map_sum] at p
  exact (Finset.sum_congr rfl fun j _ => by rw [map_smul,z j]).symm.trans p

end PFBridge
