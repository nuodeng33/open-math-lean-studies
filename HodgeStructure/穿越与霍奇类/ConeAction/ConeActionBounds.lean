import ConeActionCount

namespace ConeAction

variable {V X : Type*} [MeasurableSpace X] {H : V → ℝ}
    {v : List (Piece H X)} {p : V × V} {inputs pairs : List (V × V)}

theorem energy_nn (v : List (Piece H X)) : 0 ≤ total v := by
  induction v with
  | nil => simp [total]
  | cons u v ih =>
    rw [more]
    exact add_nonneg (MeasureTheory.integral_nonneg u.f.tame) ih

theorem balance_identity {R P A N E t : ℝ} (he : E = A - (P - N) + R) :
    E + (1 - t) * P - A =
      (1 - t) * (R + N) + t * E - t * A := by
  rw [he]
  ring

theorem two_costs {R P A N E t b U : ℝ} (he : E = A - (P - N) + R)
    (hb : (1 - t) * P + U ≤ b) :
    (1 - t) * (R + N) + t * E + U - t * A ≤ E + b - A := by
  have h := balance_identity (t := t) he
  linarith only [h, hb]

theorem blend {a e t d : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (ha : d ≤ a) (he : d ≤ e) :
    d ≤ (1 - t) * a + t * e := by
  have h := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht')
  have h' := mul_le_mul_of_nonneg_left he ht
  linarith only [h, h']

theorem signed_gap {t P N b U : ℝ} (h : paired v p inputs pairs)
    (hs : current H inputs = P - N) (hb : (1 - t) * P + U ≤ b) :
    let R := total v - (charge H p - current H inputs)
    0 ≤ R ∧
    (1 - t) * (R + N) + t * total v + U - t * charge H p ≤
      total v + b - charge H p := by
  refine ⟨sub_nonneg.mpr (area_ge h), two_costs ?_ hb⟩
  rw [← hs]
  ring

end ConeAction
