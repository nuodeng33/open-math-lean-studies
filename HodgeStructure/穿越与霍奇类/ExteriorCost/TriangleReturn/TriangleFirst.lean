import TriangleSecond

namespace TriangleReturn
open Finset CubicReturn

variable {I : Type*} [Fintype I] {c : I → ℝ} {a : ℝ}

theorem cubicFloor (hc : ∀ i, -a ≤ c i) : -a * vMass c ≤ cubic c := by
  unfold vMass cubic
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  exact (mul_le_mul_of_nonneg_right (hc i) (sq_nonneg _)).trans_eq (by ring)

theorem wtFloor (hc : ∀ i, -a ≤ c i) (t : I → ℝ) (ht : ∀ i, 0 ≤ t i) :
    -a * ∑ i, t i ≤ ∑ i, c i*t i := by
  rw [mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hc i) (ht i)

theorem rowFloor (hc : ∀ i, -a ≤ c i) (t : Cube I) :
    -a * energy t ≤ rowMass c t :=
  wtFloor hc (fun i => mass (t i)) (fun _ => mass_nn _)

theorem poly1 (ha : 0 ≤ a) : 0 < 1-3*a+2*a^2+2*a^3 := by
  by_cases h : a ≤ 1/2
  · by_cases he : a=0
    · rw [he];norm_num
    have h0 := pow_pos (lt_of_le_of_ne ha (Ne.symm he)) 3
    nlinarith [mul_nonneg (show 0 ≤ 1-a by linarith) (show 0 ≤ 1-2*a by linarith)]
  · have h0 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (le_of_not_ge h) 3
    nlinarith [sq_nonneg (4*a-3)]

theorem poly2 (ha : 0 ≤ a) : 0 < 1-3*a+a^2+5*a^3 := by
  by_cases h : a ≤ 1/4
  · nlinarith [pow_nonneg ha 3]
  · have h0 := mul_pos (sq_pos_of_pos (show 0 < a by linarith))
      (show 0 < 5*a-5/4 by linarith)
    nlinarith [sq_nonneg (1-3*a/2)]

variable [DecidableEq I]

theorem heavy {t : Cube I} (ha : 0 ≤ a) (hc : ∀ i, -a ≤ c i)
    (he : energy (column c t) ≤ 4) (hs : 2*a^2 ≤ vMass c) :
    0 < graph (column c t) none := by
  rw [graphHead]
  rw [normColumn] at he
  have hh := mul_le_mul_of_nonneg_left he ha
  have hk := mul_le_mul_of_nonneg_left hs ha
  linarith [cubicFloor hc,rowFloor hc t,poly1 ha]

theorem positiveHead {t : Cube (Option I)} {b : ℝ} (ha : 0 ≤ a)
    (hh : b ≤ a) (hc : ∀ i, -b ≤ c i)
    (hc2 : vMass c=b^2) (he : energy (column (adjoin a c) t) ≤ 4) :
    0 < graph (column (adjoin a c) t) none := by
  rw [normColumn,normAdjoin,hc2] at he
  rw [graphHead,normAdjoin,hc2,cubicAdjoin]
  have hca : ∀ i, -a ≤ adjoin a c i := by
    intro i
    cases i with
    | none => change -a ≤ a;linarith
    | some i => exact (neg_le_neg hh).trans (hc i)
  have hh₂ := cubicFloor hc
  rw [hc2] at hh₂
  have hu := mul_le_mul_of_nonneg_left he ha
  have hv := mul_nonneg (show 0 ≤ 1+3*a-2*b by linarith) (sq_nonneg b)
  linarith [rowFloor hca t,poly2 ha]

end TriangleReturn
