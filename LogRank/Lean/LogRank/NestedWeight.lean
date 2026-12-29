module

public import LogRank.NestedLabels

/-! Use a bounded list of cells to control all fractional covers and the observed advantage. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Nested

open Finset Matrix LogRankConjecture
open scoped Classical
open Tally
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {N a p u g s : ℕ}

/-- A list of m occurrences of one color, of load at most d on each
legal monochromatic rectangle. -/
def Bounded (f : X → Y → Bool) (a : Bool) (m d : ℕ) :=
  ∃ (x : Fin m → X) (y : Fin m → Y), (∀ j, f (x j) (y j) = a) ∧
    ∀ (A : Set X) (B : Set Y), (∀ u ∈ A, ∀ v ∈ B, f u v = a) →
      (univ.filter fun i => x i ∈ A ∧ y i ∈ B).card ≤ d

variable {f : X → Y → Bool} {a : Bool}

theorem Bounded.weight [Fintype I] (h : Bounded f a m d)
    (A : I → Set X) (B : I → Set Y) (v : I → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hl : ∀ i, ∀ x ∈ A i, ∀ y ∈ B i, f x y = a)
    (hc : ∀ x y, f x y = a → 1 ≤ ∑ i, if x ∈ A i ∧ y ∈ B i then v i else 0) :
    (m:ℝ) ≤ (∑ i, v i)*d := by
  obtain ⟨x,y,he,ht⟩ := h
  have hu := sum_le_sum (s := univ) (fun j _ => hc _ _ (he j))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,sum_comm] at hu
  apply hu.trans
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm (v i)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht _ _ (hl i)) (hv i)

theorem Bounded.cost (h : Bounded f a m d) (hc : Covers f a k) : m ≤ k*d := by
  obtain ⟨A,B,he⟩ := hc
  have ht := h.weight A B (fun _ => 1) (fun _ => zero_le_one)
    (fun i x hx y hy => (he x y).mpr ⟨i,hx,hy⟩) (by
      intro x y hxy
      obtain ⟨i,hi,hj⟩ := (he x y).mp hxy
      apply le_trans _ (single_le_sum (s := univ)
        (f := fun j => if x ∈ A j ∧ y ∈ B j then (1:ℝ) else 0)
        (fun _ _ => by split <;> norm_num) (mem_univ i))
      simp [hi,hj])
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at ht
  exact_mod_cast ht

theorem Bounded.gap [Fintype X] [Fintype Y]
    (h : Bounded f a m d) (hk : 0 < k) (hm : k*d < m) :
    BlockLift.SwitchGap f a k := by
  have hh : ¬ Covers f a k := fun hc => hm.not_ge (h.cost hc)
  exact ⟨hh,(no_cover_iff_gap _ _ hk).mp hh,rect_adaptive _ _,fun obs => obs.gap hk hh⟩

end LogRank.Nested
