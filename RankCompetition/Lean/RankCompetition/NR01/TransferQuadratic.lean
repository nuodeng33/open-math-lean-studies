module

public import RankCompetition.NR01.TransferVertexOrder

/-! A quadratic vanishing criterion on nonnegative vectors. Boundary
values at one-coordinate witnesses and nonnegativity on two-coordinate
witnesses give hereditary vanishing. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer
namespace Quadratic

variable {I X : Type*} [Fintype I]

def form (Q : I → I → ℝ) (w : I → ℝ) := ∑ i, ∑ j, Q i j * w i * w j

def Witnesses (w : X → I → ℝ) (f : X → ℝ) :=
  (∀ i, ∃ x, f x = 0 ∧ w x i ≠ 0 ∧ ∀ j, j ≠ i → w x j = 0) ∧
  (∀ x i j, w x i ≠ 0 → w x j ≠ 0 → i ≠ j →
    ∃ y, w y i ≠ 0 ∧ w y j ≠ 0 ∧ ∀ k, k ≠ i → k ≠ j → w y k = 0)

variable {Q : I → I → ℝ} {w : X → I → ℝ} {f : X → ℝ}

lemma one {u : I → ℝ} {i : I} (h : ∀ j, j ≠ i → u j = 0) :
    form Q u = Q i i * u i * u i := by
  unfold form
  rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => by simp [h j hj])]
  rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => by rw [h j hj,mul_zero])]

lemma two {u : I → ℝ} {i j : I} (hne : i ≠ j)
    (hs : ∀ i j, Q i j = Q j i) (hz : ∀ i, Q i i = 0)
    (h : ∀ k, k ≠ i → k ≠ j → u k = 0) :
    form Q u = 2 * Q i j * u i * u j := by
  have hl (k : I) :
      ∑ l, Q k l * u k * u l = ∑ l ∈ ({i,j} : Finset I), Q k l * u k * u l := by
    symm
    refine sum_subset (subset_univ _) ?_
    intro l _ hne'
    have ha : l ≠ i ∧ l ≠ j := by simpa using hne'
    rw [h l ha.1 ha.2,mul_zero]
  have ht : form Q u = ∑ k ∈ ({i,j} : Finset I), ∑ l, Q k l * u k * u l := by
    symm
    refine sum_subset (subset_univ _) ?_
    intro k _ hne'
    have ha : k ≠ i ∧ k ≠ j := by simpa using hne'
    simp [h k ha.1 ha.2]
  rw [ht,sum_pair hne,hl,hl,sum_pair hne,sum_pair hne,hz,hz,hs j i]
  ring

theorem hereditary (hn : ∀ x i, 0 ≤ w x i) (hp : ∀ x, 0 ≤ f x)
    (h : Witnesses w f) (hs : ∀ i j, Q i j = Q j i) (hf : ∀ x, f x = form Q (w x))
    {x y : X} (hx : f x = 0) (hy : ∀ i, w x i = 0 → w y i = 0) : f y = 0 := by
  have hz (i) : Q i i = 0 := by
    obtain ⟨z,hz,hi,he⟩ := h.1 i
    rw [hf,one he] at hz
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hi)).resolve_right hi
  have hnn (i j) : 0 ≤ Q i j * w x i * w x j := by
    by_cases hi : w x i = 0
    · simp [hi]
    by_cases hj : w x j = 0
    · simp [hj]
    by_cases hne : i = j
    · simp [hne,hz]
    obtain ⟨z,hi',hj',he⟩ := h.2 x i j hi hj hne
    have ht := hp z
    rw [hf,two hne hs hz he] at ht
    have hu := nonneg_of_mul_nonneg_left ht ((hn z j).lt_of_ne hj'.symm)
    have hv := nonneg_of_mul_nonneg_left hu ((hn z i).lt_of_ne hi'.symm)
    have hq := nonneg_of_mul_nonneg_right hv (by norm_num : (0 : ℝ) < 2)
    exact mul_nonneg (mul_nonneg hq (hn _ _)) (hn _ _)
  rw [hf,form] at hx ⊢
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  have h₁ := (sum_eq_zero_iff_of_nonneg (fun a _ => sum_nonneg (s := univ)
    (fun b _ => hnn a b))).mp hx i (mem_univ _)
  have h₂ := (sum_eq_zero_iff_of_nonneg (fun b _ => hnn i b)).mp h₁ j (mem_univ _)
  rcases mul_eq_zero.mp h₂ with h₂|hj
  · rcases mul_eq_zero.mp h₂ with hq|hi
    · simp [hq]
    simp [hy i hi]
  simp [hy j hj]

end Quadratic
end RankCompetition.NR01.Transfer
