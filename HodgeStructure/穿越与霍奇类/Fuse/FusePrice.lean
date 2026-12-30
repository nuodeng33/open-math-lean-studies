import FuseGlobal

namespace ExactEdges
open JointSlope Finset
noncomputable section


def loss (p u v x : ℝ) := p*u^2+(1-p)*v^2-p*(1-p)*x

theorem square_split (p u v x : ℝ) :
    loss p u v x = (p*u-(1-p)*v)^2 + p*(1-p)*((u+v)^2-x) := by
  unfold loss
  ring

theorem neg_test {u v x : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ loss p u v x) : x ≤ (u+v)^2 := by
  let p := v/(u+v)
  have he : p*(u+v)=v := div_mul_cancel₀ _ (by positivity : u+v ≠ 0)
  have ha : 0 < p := by unfold p; positivity
  have hb : p < 1 := (div_lt_one (by positivity : 0 < u+v)).mpr (by linarith)
  have hh := h p ha.le hb.le
  rw [square_split,show p*u-(1-p)*v = 0 by linarith,zero_pow (by decide : 2 ≠ 0),
    zero_add] at hh
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (mul_pos ha (sub_pos.mpr hb)))

theorem all_proportions {u v x : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ loss p u v x) ↔ x ≤ (u+v)^2 := by
  constructor
  · intro h
    have hg (t : ℝ) (ht : 0 < t) : x ≤ ((u+t)+(v+t))^2 := by
      apply neg_test (by positivity) (by positivity)
      intro p hp hq
      have hh := h p hp hq
      unfold loss at *
      have hf : u^2 ≤ (u+t)^2 := by nlinarith
      have hs : v^2 ≤ (v+t)^2 := by nlinarith
      linarith [mul_le_mul_of_nonneg_left hf hp,
        mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hq)]
    have hc : Continuous (fun t : ℝ => ((u+t)+(v+t))^2) := by fun_prop
    have hl := isClosed_le (continuous_const (y := x)) hc
    have hh := closure_minimal (s := Set.Ioi (0:ℝ)) (fun _ ht => hg _ ht) hl
    rw [closure_Ioi] at hh
    simpa using (show x ≤ (u+0+(v+0))^2 from hh (show (0:ℝ) ∈ Set.Ici 0 by simp))
  intro h p hp hq
  rw [square_split]
  exact add_nonneg (sq_nonneg _) (mul_nonneg
    (mul_nonneg hp (sub_nonneg.mpr hq)) (sub_nonneg.mpr h))

end
end ExactEdges
