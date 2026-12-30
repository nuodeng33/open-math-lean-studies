import KSFinalSlBase
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace KSFinal
namespace SupportLimit

open Finset

variable {d B : ℕ} {I : Type*}

theorem radii (h : 1 < B) :
    (∀ i : Fin d, 0 < B^i.val ∧ B^i.val < B^d) ∧
      (∑ i : Fin d, B^i.val) < B^d := by
  constructor
  · exact fun i => ⟨pow_pos (by omega) _,Nat.pow_lt_pow_right h i.isLt⟩
  let x : Fin d → ℕ := fun _ => 1
  have := bounded x (B := B) (fun _ => h)
  simpa [digits,x] using this

theorem minimum {s : Finset (Exponent d)} (h : 1 < B)
    (p : ∀ x ∈ s, ∀ i, x.2 i < B) (n : s.Nonempty) :
    ∃ x ∈ s, ∀ y ∈ s, y ≠ x → weight B x < weight B y := by
  obtain ⟨x,hx,e⟩ := s.exists_min_image (weight B) n
  exact ⟨x,hx,fun y hy ne =>
    lt_of_le_of_ne (e y hy) (fun a =>
      ne (different (by omega) y x (p _ hy) (p _ hx) a.symm))⟩

theorem simultaneous [Fintype I] (s : I → Finset (Exponent d))
    (ne : ∀ i, (s i).Nonempty) :
    ∃ B : ℕ, 1 < B ∧
      (∀ j : Fin d, 0 < B^j.val ∧ B^j.val < B^d) ∧ (∑ j : Fin d, B^j.val) < B^d ∧
      ∀ i, ∃ x ∈ s i, ∀ y ∈ s i, y ≠ x → weight B x < weight B y := by
  let B := 2 + ∑ i, ∑ x ∈ s i, ∑ j, x.2 j
  have h : 1 < B := by unfold B; omega
  refine ⟨B,h,(radii h).1,(radii h).2,fun i => minimum h ?_ (ne i)⟩
  intro x hx j
  have a : x.2 j ≤ ∑ k, x.2 k :=
    single_le_sum (f := x.2) (fun _ _ => Nat.zero_le _) (mem_univ _)
  have b : (∑ k, x.2 k) ≤ ∑ y ∈ s i, ∑ k, y.2 k :=
    single_le_sum (f := fun y : Exponent d => ∑ k, y.2 k) (fun _ _ => Nat.zero_le _) hx
  have c : (∑ y ∈ s i, ∑ k, y.2 k) ≤ ∑ l, ∑ y ∈ s l, ∑ k, y.2 k :=
    single_le_sum (f := fun l => ∑ y ∈ s l, ∑ k, y.2 k)
      (fun _ _ => Nat.zero_le _) (mem_univ _)
  unfold B
  omega

end SupportLimit
end KSFinal
