import ConeActionWalk

namespace ConeAction

open MeasureTheory

variable {V X : Type*} [MeasurableSpace X] {H : V → ℝ}
    {v : List (Piece H X)} {p : V × V} {inputs pairs : List (V × V)}

def paired (v : List (Piece H X)) (p : V × V) (inputs pairs : List (V × V)) :=
  (visits v).Perm ((p :: inputs.map turn) ++ pairs ++ pairs.map turn)

theorem signed_balance (h : paired v p inputs pairs) :
    current H (visits v) = charge H p - current H inputs := by
  rw [pair_off H h, cons_charge, reversal, sub_eq_add_neg]

theorem area_ge (h : paired v p inputs pairs) :
    charge H p - current H inputs ≤ total v := by
  rw [← signed_balance h]
  exact walk_ge v

theorem area_gt (h : paired v p inputs pairs) (he : ∃ u ∈ v, escapes u) :
    charge H p - current H inputs < total v := by
  rw [← signed_balance h]
  exact walk_gt v he

theorem silent_inputs {i : List (V × V)} (hi : ∀ x ∈ i, charge H x = 0) :
    current H i = 0 := by
  induction i with
  | nil => simp [current]
  | cons x i ih =>
    rw [cons_charge, hi x List.mem_cons_self, zero_add]
    exact ih fun y hy => hi y (List.mem_cons_of_mem _ hy)

theorem isolated_output {b : ℝ} (h : paired v p inputs pairs)
    (hi : ∀ x ∈ inputs, charge H x = 0) (hb : 0 ≤ b) :
    charge H p ≤ total v + b ∧
    (charge H p = total v + b → b = 0 ∧ ∀ u ∈ v, ¬escapes u) := by
  have ge := area_ge h
  rw [silent_inputs hi, sub_zero] at ge
  refine ⟨by linarith, fun he => ⟨by linarith, ?_⟩⟩
  intro u hu hu'
  have gt := area_gt h ⟨u, hu, hu'⟩
  rw [silent_inputs hi, sub_zero] at gt
  linarith

end ConeAction
