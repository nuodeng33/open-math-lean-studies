import ConeActionWords

namespace ConeAction

variable {V X : Type*} [MeasurableSpace X] {H : V → ℝ}
    {v : List (Piece H X)} {p : V × V} {P N Z pairs : List (V × V)}
    {t δ : ℝ} {b : V × V → ℝ}

noncomputable def missed (v : List (Piece H X)) (p : V × V) (P N Z : List (V × V)) :=
  total v - (charge H p - current H (P ++ N ++ Z))

theorem error_weight (h : paired v p (P ++ N ++ Z) pairs)
    (hz : ∀ x ∈ Z, charge H x = 0)
    (ha : ∀ x ∈ P, (1 - t) * charge H x ≤ b x)
    (hg : δ ≤ (1 - t) * (missed v p P N Z + current H (N.map turn)) +
        t * total v + weight b (N ++ Z)) :
    δ - t * charge H p ≤ total v + weight b (P ++ N ++ Z) - charge H p := by
  have hcost := (signed_gap h (split_inputs H hz) (budget (N := N) (Z := Z) ha)).2
  exact le_trans (sub_le_sub_left_or_right hg) hcost
where
  sub_le_sub_left_or_right {x y z : ℝ} (h : x ≤ y) : x - z ≤ y - z := by linarith

theorem exit_weight (h : paired v p (P ++ N ++ Z) pairs)
    (hz : ∀ x ∈ Z, charge H x = 0)
    (ha : ∀ x ∈ P, (1 - t) * charge H x ≤ b x)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hn : ∀ x ∈ N, charge H x ≤ 0)
    (hb : ∀ x ∈ N ++ Z, 0 ≤ b x)
    (hr : δ ≤ missed v p P N Z) (he : δ ≤ total v) :
    δ - t * charge H p ≤ total v + weight b (P ++ N ++ Z) - charge H p := by
  have hi : 0 ≤ current H (N.map turn) := by
    apply word_nn
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    rw [turn_neg]
    exact neg_nonneg.mpr (hn y hy)
  exact error_weight h hz ha (le_trans (blend ht ht' (le_trans hr (le_add_of_nonneg_right hi)) he)
    (le_add_of_nonneg_right (word_nn hb)))

theorem local_weight (h : paired v p (P ++ N ++ Z) pairs)
    (hz : ∀ x ∈ Z, charge H x = 0)
    (ha : ∀ x ∈ P, (1 - t) * charge H x ≤ b x)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hb : ∀ x ∈ N ++ Z, 0 ≤ b x)
    (hr : δ ≤ current H (N.map turn) + weight b (N ++ Z)) :
    (1 - t) * δ - t * charge H p ≤ total v + weight b (P ++ N ++ Z) - charge H p := by
  apply error_weight h hz ha
  have hmiss : 0 ≤ missed v p P N Z := sub_nonneg.mpr (area_ge h)
  linarith only [mul_nonneg (sub_nonneg.mpr ht') hmiss, mul_nonneg ht (energy_nn v),
    mul_nonneg ht (word_nn hb), mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr ht')]

end ConeAction
