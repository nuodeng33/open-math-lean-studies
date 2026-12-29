module

public import LogRank.ErasureThird

/-! Real homogeneous halfspaces cannot read a larger cube even if ties are allowed on the negative side. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Erasure

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Greedy
variable {z a s j : ℕ} {f : X → Y → Bool}

open Module
variable {g : X → Y → Bool} {M : Matrix X Y ℝ}

def Reads (M : Matrix X Y ℝ) (g : X → Y → Bool) :=
  ∀ x y, g x y = true ↔ 0 < M x y

theorem independentAt {E : Matrix X Y ℝ} (C : Cube g E n) (t : X → ℝ)
    (h : ∀ x y, E x y = 0 → (g x y = true ↔ t x < M x y)) :
    LinearIndependent ℝ (fun i => M (C.points i)) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  by_contra hn
  let u := fun j => decide (0 < a j)
  let v := fun j => decide (a j < 0)
  let U (j : Fin n) := M (C.points j) (C.labels u)
  let V (j : Fin n) := M (C.points j) (C.labels v)
  have hp (j : Fin n) : t (C.points j) < U j ↔ 0 < a j := by
    unfold U
    rw [← h _ _ (C.clear _ _),C.reads]
    simp [u]
  have hq (j : Fin n) : t (C.points j) < V j ↔ a j < 0 := by
    unfold V
    rw [← h _ _ (C.clear _ _),C.reads]
    simp [v]
  have hz (w : Fin n → Bool) :
      ∑ j, a j * M (C.points j) (C.labels w) = 0 := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun ha (C.labels w)
  have hs (j) (hj : a j ≠ 0) : 0 < a j * (U j - V j) := by
    rcases lt_or_gt_of_ne hj with h₁|h₁
    · exact mul_pos_of_neg_of_neg h₁ (sub_neg.mpr
        ((not_lt.mp (mt (hp j).mp h₁.not_gt)).trans_lt ((hq j).mpr h₁)))
    exact mul_pos h₁ (sub_pos.mpr
      ((not_lt.mp (mt (hq j).mp h₁.not_gt)).trans_lt ((hp j).mpr h₁)))
  have ht : 0 < ∑ j, a j * (U j - V j) := by
    apply sum_pos'
    · intro j _
      by_cases hj : a j = 0
      · simp [hj]
      exact (hs j hj).le
    exact ⟨i,mem_univ _,hs i hn⟩
  simp only [U,V,mul_sub,sum_sub_distrib,hz,sub_self,lt_self_iff_false] at ht

theorem threshold_small [Fintype Y] {E : Matrix X Y ℝ} (t : X → ℝ)
    (h : ∀ x y, E x y = 0 → (g x y = true ↔ t x < M x y)) (hr : M.rank ≤ d) : Small g E d := by
  intro n C
  have hi := independentAt C t h
  have hh := finrank_span_eq_card hi
  rw [Fintype.card_fin] at hh
  have h₁ : n = (M.submatrix C.points id).rank :=
    hh.symm.trans (finrank_span_range_row _)
  exact h₁.le.trans ((rank_submatrix_le M _ _).trans hr)

theorem Reads.small [Fintype Y] (h : Reads M g) (hr : M.rank ≤ d) : Small g 0 d :=
  threshold_small (M := M) (fun _ => 0) (fun x y _ => h x y) hr

end LogRank.Erasure
