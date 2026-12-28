module

public import CostFlatness.LocalCount

@[expose] public section
namespace MultiplicationBudget.CostFlatness
open ReverseBounds StableProfiles Finset MeasureTheory Filter
noncomputable section

variable (P : Sample)

/-- The weighted count of windows is dominated by a fixed finite
sum of translated fields. Endpoints are handled by the same floor. -/
lemma translate_cover (w : ℕ → ℝ) (upper : ∀ i ∈ P.s, w i ≤ 1) (t : ℝ) :
    ∑ i ∈ P.s, w i * box (P.g i) t ≤
      2*∑ k ∈ Finset.range 6, P.field (t+shift k) := by
  unfold Sample.field
  rw [sum_comm (s := Finset.range 6),mul_sum]
  apply sum_le_sum
  intro i hi
  exact (mul_le_of_le_one_left (box_pos ..) (upper i hi)).trans (box_shifts ..)

namespace Flat

variable {P} {K u : ℝ} {e : ℝ → ℝ} (h : Flat P K u e)
include h

lemma weighted_error (w : ℕ → ℝ) (upper : ∀ i ∈ P.s, w i ≤ 1) :
    ∑ i ∈ P.s, w i * (∫ t, e t * box (P.g i) t) ≤ 24*tol P K u := by
  have shifts (k : ℕ) (_ : k ∈ Finset.range 6) := h.translated (shift k)
  have part (i : ℕ) (_ : i ∈ P.s) := (h.box_error i).const_mul (w i)
  have cmp : (∫ t, ∑ i ∈ P.s, w i * (e t*box (P.g i) t)) ≤
      ∫ t, 2*∑ k ∈ Finset.range 6, P.field (t+shift k) * e t := by
    apply integral_mono (integrable_finsetSum _ part) ((integrable_finsetSum _ shifts).const_mul _)
    intro t
    have cap := mul_le_mul_of_nonneg_right (translate_cover P w upper t) (h.nonneg t)
    rw [mul_assoc,sum_mul,sum_mul] at cap
    exact le_trans (le_of_eq (sum_congr rfl (fun _ _ => by ring))) cap
  rw [integral_finsetSum _ part,integral_const_mul,integral_finsetSum _ shifts] at cmp
  simp_rw [integral_const_mul] at cmp
  refine cmp.trans ?_
  have hs := sum_le_sum (s := Finset.range 6) (fun k _ => h.shift_error (shift k))
  rw [sum_const,card_range,nsmul_eq_mul] at hs
  norm_num only [Nat.cast_ofNat] at hs
  linarith only [hs]

theorem weighted (w : ℕ → ℝ) (hw : ∀ i ∈ P.s, 0 ≤ w i ∧ w i ≤ 1) :
    ∑ i ∈ P.s, w i * P.Q i ≤ 6*K*(∑ i ∈ P.s, w i)+24*tol P K u := by
  have le := sum_le_sum (s := P.s) fun i hi =>
    mul_le_mul_of_nonneg_left (h.Q_error i) (hw i hi).1
  simp only [mul_add,sum_add_distrib,←sum_mul] at le
  linarith only [le,h.weighted_error w (fun i hi => (hw i hi).2)]

lemma neighborhood :
    ∑ i ∈ P.s, (P.g i).h * P.Q i ≤ 792*tol P K u := by
  have le := h.weighted (fun i => (P.g i).h)
    (fun i _ => ⟨(P.g i).height,(P.g i).height_le⟩)
  have heights := h.height
  unfold Sample.heightSum at heights
  linarith only [le,heights]

lemma future :
    ∑ i ∈ P.s, ∑ j ∈ P.post i, (P.g i).dev (P.g j) ≤ 1585*tol P K u := by
  refine P.future.trans ?_
  have eq : ∑ i ∈ P.s, 2*(P.g i).h*P.Q i = 2*∑ i ∈ P.s, (P.g i).h * P.Q i := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_assoc ..
  rw [sum_add_distrib,eq]
  have cap := h.reserve
  unfold Sample.slackSum at cap
  linarith only [cap,h.neighborhood]

end Flat

end
end MultiplicationBudget.CostFlatness
