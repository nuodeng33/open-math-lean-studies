import SpinOrbit
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace SpinSource

variable {n : ℕ} {ι : Type*} [Fintype ι] {d : ι → ℕ}

theorem two (T : ∀ a, Table n (d a)) (e : ∀ a, Fin (d a)) (i : Fin n)
    (h : 2 ≤ ∑ a, (T a).wt (e a) i) :
    ∃ a b, a ≠ b ∧ 2 ^ n ≤ d a ∧ 2 ^ n ≤ d b := by
  classical
  obtain ⟨a,ha⟩ : ∃ a, (T a).wt (e a) i ≠ 0 := by
    by_contra! hz
    simp [hz] at h
  obtain ⟨b,hb,hne⟩ : ∃ b, (T b).wt (e b) i ≠ 0 ∧ b ≠ a := by
    by_contra! hz
    have he : (∑ b, (T b).wt (e b) i) = (T a).wt (e a) i :=
      Finset.sum_eq_single a (fun b _ hba => by
        by_contra hne
        exact hba (hz b hne)) (fun h => False.elim (h (Finset.mem_univ _)))
    have ha' := width (T a) (e a) i
    omega
  exact ⟨a,b,hne.symm,orbit (T a) ha,orbit (T b) hb⟩

theorem total (T : ∀ a, Table n (d a)) (e : ∀ a, Fin (d a)) (i : Fin n)
    (h : 2 ≤ ∑ a, (T a).wt (e a) i) :
    2 ^ (n+1) ≤ ∑ a, d a := by
  classical
  obtain ⟨a,b,hab,ha,hb⟩ := two T e i h
  have hsum : d a + d b ≤ ∑ a, d a := by
    have h0 : ({a,b} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
    simpa [hab] using Finset.sum_le_sum_of_subset_of_nonneg h0
      (f:=d) (fun _ _ _ => Nat.zero_le _)
  rw [pow_succ]
  omega

theorem genus {g : ι → ℕ} (T : ∀ a, Table 10 (2*g a))
    (e : ∀ a, Fin (2*g a)) (i : Fin 10)
    (h : 2 ≤ ∑ a, (T a).wt (e a) i) :
    ∃ a b, a ≠ b ∧ 512 ≤ g a ∧ 512 ≤ g b := by
  obtain ⟨a,b,hab,ha,hb⟩ := two T e i h
  exact ⟨a,b,hab,by omega,by omega⟩

theorem plane_bound {g z : ι → ℕ} (T : ∀ a, Table 10 (2*g a))
    (e : ∀ a, Fin (2*g a)) (i : Fin 10)
    (h : 2 ≤ ∑ a, (T a).wt (e a) i)
    (hgen : ∀ a, g a ≤ z a ^ 2 + 1) :
    ∃ a b, a ≠ b ∧ 23 ≤ z a ∧ 23 ≤ z b := by
  have rule : ∀ a, 512 ≤ g a → 23 ≤ z a := by
    intro a ha
    by_contra! hlt
    have hu := Nat.pow_le_pow_left (show z a ≤ 22 by omega) 2
    have hg := hgen a
    omega
  obtain ⟨a,b,hab,ha,hb⟩ := genus T e i h
  exact ⟨a,b,hab,rule a ha,rule b hb⟩

end SpinSource
