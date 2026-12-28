module

public import StructureCompetition.BinaryForms.CubicPath

/-! Quantitative cubic improvement at every signed orthogonal pair and exclusion of all small supports. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {s t a b : ℝ} {d : ℕ} {P : ℝ[X]} {S : Finset ℝ} {w : ℝ → ℝ}

theorem cubic_improvement (ho : cos (s-t)=0) (ha : |a|=1) (hb : |b|=1)
    {δ : ℝ} (hδ : 0<δ) (h₁ : δ≤1) :
    ∃ Q, Form 3 Q ∧ Feasible 3 Q ∧
      energy 3 (Q-twoAxes 3 s t a b)≤δ^2 ∧
      2 + δ^3/256 ≤ energy 3 Q := by
  let r := 1+δ/16
  have hr : 1<r := by unfold r;linarith
  have hl : r≤17/16 := by unfold r;linarith
  have hp : 0<r := zero_lt_one.trans hr
  have hu : r^2≤2 := (pow_le_pow_left₀ hp.le hl 2).trans (by norm_num)
  refine ⟨_,cubic_form (axes_form _ s t a b) (bisector_form s t a b) r,
    cubic_feasible ho ha hb hu,?_,?_⟩
  · rw [cubic_distance ho ha hb]
    have hq : r^4+2*r^3-r+1≤12 := by
      linarith only [hr,pow_le_pow_left₀ hp.le hl 4,pow_le_pow_left₀ hp.le hl 3]
    have ht : r-1=δ/16 := by unfold r;ring
    rw [ht]
    linarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg (δ/16)),sq_nonneg δ]
  rw [cubic_energy ho ha hb]
  have ht : δ/8≤r^2-1 := by unfold r;linarith only [sq_nonneg δ]
  linarith only [pow_le_pow_left₀ (by positivity) ht 3]

theorem cubic_not_maximal (ho : cos (s-t)=0) (ha : |a|=1) (hb : |b|=1) :
    ¬LocalMaximum 3 (twoAxes 3 s t a b) := by
  rintro ⟨_,_,r,hr,h⟩
  let δ := min (r/2) 1
  have hδ : 0<δ := lt_min (by positivity) zero_lt_one
  have hl : δ≤1 := min_le_right _ _
  obtain ⟨Q,hq,hf,hd,he⟩ := cubic_improvement ho ha hb hδ hl
  have hh : δ^2<r := by
    rw [sq]
    exact (mul_le_of_le_one_right hδ.le hl).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hm := h Q hq hf (hd.trans_lt hh)
  rw [two_energy ho ha hb (by decide)] at hm
  linarith only [hm,he,pow_pos hδ 3]

theorem Support.large (h : Support d P S w) (hm : LocalMaximum d P) (hd : 3≤d) :
    3≤S.card := by
  by_contra! hc
  have hp := Finset.card_pos.mpr h.nonempty
  rcases (show S.card=1 ∨ S.card=2 by omega) with he|he
  · obtain ⟨s,rfl⟩ := Finset.card_eq_one.mp he
    have ha := h.sign s (by simp)
    rw [h.single.2] at hm
    exact axis_not_maximal (by omega : 2≤d) ha hm
  obtain ⟨s,t,hn,rfl⟩ := Finset.card_eq_two.mp he
  obtain ⟨_,_,ho,hp⟩ := h.double hn (by omega)
  have ha := h.sign s (by simp)
  have hb := h.sign t (by simp)
  rw [hp] at hm
  rcases hd.eq_or_lt with rfl|h'
  · exact cubic_not_maximal ho ha hb hm
  exact two_not_maximal h' ho ha hb hm

end
end StructureCompetition.BinaryForms
