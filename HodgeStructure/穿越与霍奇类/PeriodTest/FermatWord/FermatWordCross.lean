import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace FermatWord
noncomputable section

def slack (x : ℝ) : ℝ :=
  if Int.fract x = 0 then 1 else min (Int.fract x) (1 - Int.fract x)

theorem slack_pos (x : ℝ) : 0 < slack x := by
  unfold slack
  split
  · exact zero_lt_one
  · next h => exact lt_min ((Int.fract_nonneg x).lt_of_ne (Ne.symm h)) (sub_pos.mpr (Int.fract_lt_one x))

theorem pair_cross (x h : ℝ) (hh : 0 < h) (hs : h < slack x) :
    Int.fract (x+h) ≠ 0 ∧ Int.fract (x-h) ≠ 0 ∧
    Int.fract (x-h) - Int.fract (x+h) =
      (if Int.fract x = 0 then 1 else 0) - 2*h := by
  have hp : Int.fract (x+h) = Int.fract x + h := by
    rw [← Int.fract_fract_add]
    apply Int.fract_eq_self.mpr
    refine ⟨add_nonneg (Int.fract_nonneg x) hh.le, ?_⟩
    unfold slack at hs
    split at hs
    · next hx => rwa [hx,zero_add]
    · linarith [(lt_min_iff.mp hs).2]
  refine ⟨by rw [hp]; exact (add_pos_of_nonneg_of_pos (Int.fract_nonneg x) hh).ne', ?_⟩
  unfold slack at hs
  split at hs
  · next hx =>
      have hm : Int.fract (x-h) = 1-h := by
        rw [sub_eq_add_neg, ← Int.fract_fract_add, hx, zero_add, Int.fract_neg,
          Int.fract_eq_self.mpr ⟨hh.le,hs⟩]
        rw [Int.fract_eq_self.mpr ⟨hh.le,hs⟩]
        exact hh.ne'
      rw [hp,hm,hx,ite_eq_left rfl]
      constructor <;> linarith
  · next hx =>
      have hp' := (lt_min_iff.mp hs).1
      have hm : Int.fract (x-h) = Int.fract x - h := by
        rw [sub_eq_add_neg, ← Int.fract_fract_add]
        exact Int.fract_eq_self.mpr ⟨by linarith, by linarith [Int.fract_lt_one x]⟩
      rw [hp,hm,ite_eq_right hx]
      constructor <;> linarith


def turn (v : ℝ) : ℤ := if 0 < v then 1 else -1

theorem cross (x v t : ℝ) (hv : v ≠ 0) (ht : 0 < t) (hs : t < slack x / |v|) :
    Int.fract (x+v*t) ≠ 0 ∧ Int.fract (x+v*(-t)) ≠ 0 ∧
    Int.fract (x+v*(-t)) - Int.fract (x+v*t) =
      (if Int.fract x = 0 then (turn v : ℝ) else 0) - 2*v*t := by
  have hp : 0 < |v| := abs_pos.mpr hv
  have he := pair_cross x (|v| * t) (mul_pos hp ht)
      ((mul_comm |v| t).trans_lt ((lt_div_iff₀ hp).mp hs))
  rcases lt_or_gt_of_ne hv with hm | hm
  · rw [abs_of_neg hm, neg_mul, sub_neg_eq_add] at he
    rw [mul_neg]
    refine ⟨he.2.1, he.1, ?_⟩
    have hd := he.2.2
    unfold turn
    rw [ite_eq_right (not_lt.mpr hm.le)]
    by_cases hz : Int.fract x = 0 <;> simp [hz] at hd ⊢ <;> linarith
  · rw [abs_of_pos hm] at he
    rw [mul_neg, ← sub_eq_add_neg]
    refine ⟨he.1, he.2.1, ?_⟩
    have hd := he.2.2
    unfold turn
    rw [ite_eq_left hm, Int.cast_one, mul_assoc, hd]


theorem all_cross {I : Type} [Fintype I] (x v : I → ℝ) (hv : ∀ i, v i ≠ 0)
    (c : ℝ)
    (hc : ∀ t : ℝ, (∀ i, Int.fract (x i + v i * t) ≠ 0) →
      (∑ i : I, Int.fract (x i + v i * t)) = c) :
    (∑ i : I, if Int.fract (x i) = 0 then turn (v i) else 0) = 0 := by
  classical
  let z : ℤ := ∑ i : I, if Int.fract (x i) = 0 then turn (v i) else 0
  have eqn (t : ℝ) (ht : 0 < t) (hs : ∀ i, t < slack (x i) / |v i|) :
      (z : ℝ) = 2 * (∑ i, v i) * t := by
    have hp (i : I) := cross (x i) (v i) t (hv i) ht (hs i)
    have hd := Finset.sum_congr (s₂ := Finset.univ) rfl fun i _ => (hp i).2.2
    rw [Finset.sum_sub_distrib, hc (-t) (fun i => (hp i).2.1),
      hc t (fun i => (hp i).1), sub_self, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum] at hd
    unfold z
    rw [Int.cast_sum]
    simp only [apply_ite Int.cast, Int.cast_zero]
    exact sub_eq_zero.mp hd.symm
  cases isEmpty_or_nonempty I with
  | inl hd => exact Finset.sum_of_isEmpty _
  | inr he =>
    obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ
        (fun i => slack (x i) / |v i|) Finset.univ_nonempty
    let t := slack (x a) / |v a|
    have ht : 0 < t := div_pos (slack_pos _) (abs_pos.mpr (hv a))
    have hmin (i : I) : t ≤ slack (x i) / |v i| := ha i (Finset.mem_univ _)
    have heq : (z : ℝ) = 0 := by
      linarith [eqn (t/2) (by linarith)
          (fun i => lt_of_lt_of_le (by linarith : t/2 < t) (hmin i)),
        eqn (t/4) (by linarith)
          (fun i => lt_of_lt_of_le (by linarith : t/4 < t) (hmin i))]
    exact Int.cast_eq_zero.mp heq

end
end FermatWord
