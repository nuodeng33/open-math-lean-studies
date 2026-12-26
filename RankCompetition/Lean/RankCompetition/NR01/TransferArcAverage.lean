module

public import RankCompetition.NR01.TransferOddLinks

/-! If a cell is expressed as a sum of nonnegative terms, at least
one positive term avoids any prescribed strict increase of its
normalized conjugate above the corresponding cell value. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Arc
open OddPower

variable {n : ℕ} {I : Type*}

lemma ratio.sum {f q : I → ℝ} {v : ℝ} {S : Finset I}
    (ho : Odd n) (hn : 3 ≤ n)
    (hh : ratio n (∑ k ∈ S, f k) v) (hq : ∀ k ∈ S, ratio n (f k) (q k)) :
    (∑ k ∈ S, f k)*v = ∑ k ∈ S, f k*q k := by
  have hu := Rel.transfer hh (Rel.sum S (v := fun k => -4*cos (theta n)*f k*q k) hq)
    ho.pos (Nat.coprime_two_left.mpr ho) rfl
  simp only [mul_assoc (-4*cos (theta n))] at hu
  rw [← mul_sum] at hu
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num : (-4 : ℝ) ≠ 0) (Odd.Gon.cos_pos hn).ne') hu

lemma ratio.missing [Fintype I] {f : I → ℝ} {x v : ℝ}
    (ho : Odd n) (hn : 3 ≤ n)
    (hf : ∀ k, 0 ≤ f k) (hp : 0 < x) (he : x = ∑ k, f k) (h : ratio n x v) :
    ∃ k, 0 < f k ∧ ¬∃ q, v < q ∧ ratio n (f k) q := by
  by_contra hh
  let S := univ.filter fun k => 0 < f k
  have hs : x = ∑ k ∈ S, f k := by
    rw [he]
    symm
    exact sum_subset (filter_subset _ _) fun k hk h =>
      le_antisymm (le_of_not_gt (fun h' => h (mem_filter.mpr ⟨hk,h'⟩))) (hf k)
  have hS : S.Nonempty := by
    by_contra! hempty
    rw [hempty,sum_empty] at hs
    exact hp.ne' hs
  have hm (k) (hk : k ∈ S) : ∃ q, v < q ∧ ratio n (f k) q :=
    Classical.byContradiction fun he' => hh ⟨k,(mem_filter.mp hk).2,he'⟩
  choose! q hq ht using hm
  rw [hs] at h
  have ha := ratio.sum ho hn h ht
  rw [sum_mul] at ha
  exact (sum_lt_sum_of_nonempty hS fun k hk =>
    mul_lt_mul_of_pos_left (hq k hk) (mem_filter.mp hk).2).ne ha

end RankCompetition.NR01.Transfer.Arc
