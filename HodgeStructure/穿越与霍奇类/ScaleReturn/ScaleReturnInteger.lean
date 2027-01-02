import ScaleReturnTransfer

namespace ScaleReturn

open MeasureTheory Set
open scoped Classical

def Returns (cost : ℝ → ℝ) (can : ℕ → Prop) :=
  ∀ m : ℕ, ∀ η : ℝ, 0 < η → η ≤ 1/2 →
    ∃ r, ∀ R ≥ r, cost R < m + 1 - η → can m

theorem eventual_floor {cost : ℝ → ℝ} {can : ℕ → Prop}
    (h : Returns cost can) {m : ℕ} (hn : ¬can m)
    {η : ℝ} (hp : 0 < η) :
    ∃ r, ∀ R ≥ r, (m : ℝ) + 1 - η < cost R := by
  have he : 0 < min (η / 2) (1 / 2) := by positivity
  obtain ⟨r,hr⟩ := h m _ he (min_le_right _ _)
  refine ⟨r,fun R hR => ?_⟩
  have hl := le_of_not_gt (show ¬ cost R < (m : ℝ) + 1 - min (η/2) (1/2) from
    fun hx => hn (hr R hR hx))
  have hh := min_le_left (η/2) (1/2)
  linarith

theorem integer_barrier {cost : ℝ → ℝ} {can : ℕ → Prop}
    (h : Returns cost can) (m : ℕ)
    (he : ∃ η : ℝ, 0 < η ∧ ∀ r, ∃ R ≥ r, cost R ≤ m + 1 - η) : can m := by
  by_contra hn
  obtain ⟨η,hp,hi⟩ := he
  obtain ⟨r,hr⟩ := eventual_floor h hn hp
  obtain ⟨R,hR,hl⟩ := hi r
  exact (hr R hR).not_ge hl

end ScaleReturn
