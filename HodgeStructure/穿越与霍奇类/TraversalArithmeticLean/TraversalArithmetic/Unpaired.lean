import TraversalArithmetic.Dyadic
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel

namespace TraversalArithmetic
open Finset
open scoped symmDiff

variable {I G : Type*} [Fintype I] [DecidableEq I] [AddCommGroup G]

theorem full_sum (P : Finset I) (s : I → G) :
    ∑ i, (if i ∈ P then s i else 0) = ∑ i ∈ P, s i := by
  rw [sum_ite_mem, univ_inter]

def toggle (P : Finset I) (s : I → G) (i : I) : G := if i ∈ P then -s i else s i

theorem toggle_sum (P K : Finset I) (s : I → G) :
    ∑ i ∈ P ∆ K, s i = ∑ i ∈ P, s i + ∑ i ∈ K, toggle P s i := by
  rw [← full_sum (P ∆ K), ← full_sum P, ← full_sum K, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : i ∈ P <;> by_cases e : i ∈ K <;> simp [toggle,mem_symmDiff,h,e]

theorem toggle_card (P K : Finset I) :
    (↑(P ∆ K).card : Bit) = ↑P.card + ↑K.card := by
  have he : toggle P (fun _ => (1:Bit)) = fun _ => (1:Bit) := by
    funext i
    simp only [toggle,show -(1 : Bit) = 1 by decide,ite_self]
  have h := toggle_sum P K (fun _ => (1:Bit))
  rw [he] at h
  simpa only [sum_const, nsmul_eq_mul, mul_one] using h

def Apart (s : I → G) : Prop := ∀ i j, s i = s j ∨ s i = -s j → i=j

omit [Fintype I] in
theorem toggle_injective {s : I → G} (hs : Apart s) (P : Finset I) :
    Function.Injective (toggle P s) := by
  intro i j h
  apply hs i j
  unfold toggle at h
  split_ifs at h with h₁ h₂ h₃
  · exact Or.inl (neg_inj.mp h)
  · exact Or.inr (neg_eq_iff_eq_neg.mp h)
  · exact Or.inr h
  · exact Or.inl h

def negative (u : I → ℤ) : Finset I := univ.filter fun i => u i < 0

theorem gain (u : I → ℤ) (K : Finset I) :
    ∑ i ∈ negative u ∆ K, u i = ∑ i ∈ negative u, u i + ∑ i ∈ K, |u i| := by
  rw [toggle_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases h : u i < 0
  · simp [toggle,negative,h,abs_of_neg]
  · simp [toggle,negative,h,abs_of_nonneg (le_of_not_gt h)]

omit [Fintype I] in
theorem smallest_gain {u : I → ℤ} (hu : ∀ i, u i ≠ 0) {x : I}
    (hx : ∀ i, |u x| ≤ |u i|) {K : Finset I}
    (hk : ∑ i ∈ K, |u i| = |u x|) : ∃ j, K = {j} := by
  have hn : K.Nonempty := by
    by_contra! he
    rw [he, sum_empty] at hk
    exact (abs_pos.mpr (hu x)).ne hk
  obtain ⟨j,hj⟩ := hn
  refine ⟨j, ?_⟩
  by_contra he
  have hp : (K.erase j).Nonempty := by
    rw [← ne_empty_iff_nonempty, ne_eq, erase_eq_empty_iff]
    exact fun h => h.elim (fun e => notMem_empty j (e ▸ hj)) he
  have step := sum_erase_add K (fun i => |u i|) hj
  have pos : 0 < ∑ i ∈ K.erase j, |u i| := sum_pos (fun i _ => abs_pos.mpr (hu i)) hp
  have hle := hx j
  omega

theorem next_bit (x y : Bit) (h : x ≠ y) : x+1=y := by
  revert h x y
  decide

theorem unique_even_or_odd [Nonempty I] {u : I → ℤ} (hu : ∀ i, u i ≠ 0)
    {s : I → G} (hs : Apart s) (d : Bit) :
    ∃ A : Finset I, (A.card : Bit) = d ∧ ∀ B : Finset I,
      (∑ i ∈ B, u i) = ∑ i ∈ A, u i →
      (∑ i ∈ B, s i) = ∑ i ∈ A, s i → B = A := by
  let P := negative u
  by_cases hc : (P.card : Bit) = d
  · refine ⟨P,hc,?_⟩
    intro B he _
    have hk := gain u (P ∆ B)
    change ∑ i ∈ P ∆ (P ∆ B), u i = _ at hk
    rw [symmDiff_symmDiff_cancel_left,he] at hk
    by_contra hne
    have hpos : 0 < ∑ i ∈ P ∆ B, |u i| :=
      sum_pos (fun i _ => abs_pos.mpr (hu i)) (by
        rw [← ne_empty_iff_nonempty,ne_eq,symmDiff_eq_empty]
        exact Ne.symm hne)
    exact (ne_of_lt (lt_add_of_pos_right _ hpos)) hk
  obtain ⟨x,_,hx⟩ := exists_min_image univ (fun i => |u i|) univ_nonempty
  refine ⟨P ∆ {x}, by rw [toggle_card, card_singleton, Nat.cast_one]; exact next_bit _ _ hc, ?_⟩
  intro B he hsum
  let K := P ∆ B
  have hr : B = P ∆ K := (symmDiff_symmDiff_cancel_left P B).symm
  rw [hr] at he hsum ⊢
  change (∑ i ∈ negative u ∆ K, u i) = ∑ i ∈ negative u ∆ {x}, u i at he
  rw [gain,gain,sum_singleton] at he
  obtain ⟨j,hj⟩ := smallest_gain hu (x:=x) (fun i => hx i (mem_univ i)) (add_left_cancel he)
  rw [hj,toggle_sum,toggle_sum,sum_singleton,sum_singleton] at hsum
  have hh := toggle_injective hs P (add_left_cancel hsum)
  rw [hj,hh]

end TraversalArithmetic
