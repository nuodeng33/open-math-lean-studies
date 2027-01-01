import Mathlib.Algebra.Order.BigOperators.Group.Finset
import CmOrbits

namespace CyclicCM
open Finset

def path (m d i : ℕ) := m^(d-1-i)
def size (m d : ℕ) := 1 + ∑ i ∈ range d, path m d i

def subword (m d : ℕ) (a : ℕ → ℕ) (b : ℕ) : Prop :=
  b ≤ 1 ∧ a (d-1) = b ∧ ∀ i, i+1 < d → a i = m * a (i+1)

theorem full_word (m d : ℕ) : subword m d (path m d) 1 := by
  refine ⟨le_rfl, by simp [path], fun i hi => ?_⟩
  simp only [path]
  rw [show d-1-i=d-1-(i+1)+1 by omega,pow_succ']

theorem recurrence {m d : ℕ} {a : ℕ → ℕ} {b : ℕ}
    (h : subword m d a b) {i : ℕ} (hi : i < d) : a i = path m d i * b := by
  by_cases e : i=d-1
  · subst i
    simp [h.2.1,path]
  · have l : i+1 < d := by omega
    rw [h.2.2 i l,recurrence h l,(full_word m d).2.2 i l,mul_assoc]
termination_by d-i

theorem whole_or_empty {m d : ℕ} {a : ℕ → ℕ} {b : ℕ}
    (h : subword m d a b) :
      (b=0 ∧ ∀ i < d, a i=0) ∨ (b=1 ∧ ∀ i < d, a i=path m d i) := by
  have hh := h.1
  rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
  · exact Or.inl ⟨rfl,fun i hi => by rw [recurrence h hi,mul_zero]⟩
  · exact Or.inr ⟨rfl,fun i hi => by rw [recurrence h hi,mul_one]⟩

theorem lower (m d : ℕ) (hd : 0<d) : 1+m^(d-1) ≤ size m d := by
  have h := single_le_sum (s := range d) (f := path m d)
    (fun i _ => Nat.zero_le _) (mem_range.mpr hd)
  simp [size,path] at h ⊢
  exact h

theorem disjoint_cost {m d : ℕ} {a : ℕ → ℕ} {b : ℕ}
    (h : subword m d a b) (hd : 0<d)
    (nz : 0 < b + ∑ i ∈ range d, a i) :
    1 + m^(d-1) ≤ b + ∑ i ∈ range d, a i := by
  rcases whole_or_empty h with ⟨rfl,h0⟩|⟨rfl,h1⟩
  · have he : ∑ i ∈ range d, a i = 0 :=
      sum_eq_zero fun i hi => h0 i (mem_range.mp hi)
    omega
  · rw [sum_congr rfl (fun i hi => h1 i (mem_range.mp hi))]
    exact lower m d hd

end CyclicCM
