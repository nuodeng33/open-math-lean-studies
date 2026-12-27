module

public import LogRank.SignalQuiet

/-! Relative entropy optimality gives a pointwise identity relating
row errors to the logarithms of the adjusted likelihoods. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open LogRank.Positive Finset
variable {X Y : Type} [Fintype X] [Fintype Y]
    {W : X → Y → ℝ} {p : X → ℝ} {q : Y → ℝ}

theorem expectation_field (W : X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ) :
    expectation W p q = avg (fun x => p x*field W q x) := by
  have hv := value_row W p q
  rw [value,priceAt] at hv
  linarith only [hv]

theorem expectation_swap (W : X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ) :
    expectation (Function.swap W) q p = expectation W p q := by
  have hv := value_swap W p q
  rw [value,value] at hv
  linarith only [hv]

omit [Fintype X] in
theorem field_gain [Nonempty Y] (hq : Law q) (f : X → Y → Bool)
    (b : Bool) (e : ℝ) (a : ℕ) (x : X) :
    field (gain f b e a) q x = (a:ℝ)/2 * (1-field (bad f b) q x/e) := by
  have he : (∑ y, q y*gain f b e a x y) =
      (a:ℝ)/2 * ((∑ y, q y) - (∑ y, q y*bad f b x y)/e) := by
    simp only [gain,bad,mul_sum,sum_div,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  unfold field avg
  rw [he,hq.total,mul_div_assoc,sub_div,div_self
    (by positivity : (Fintype.card Y:ℝ) ≠ 0),div_right_comm _ e]

theorem Opt.centered [Nonempty X] (h : Opt W p q) (x : X) :
    expectation W p q - field W q x = 4*(div p-Real.log (p x)) := by
  have hp y : Real.log (p y) = field W q y/4 - Real.log (normExp (field W q)) := by
    rw [h.left_gibbs,gibbs,Real.log_div (Real.exp_pos _).ne' (exp_pos _).ne',Real.log_exp]
  have he : (∑ y, p y*Real.log (p y)) =
      (∑ y, p y*field W q y)/4 - Fintype.card X*Real.log (normExp (field W q)) := by
    simp only [hp,mul_sub,← mul_div_assoc,sum_sub_distrib,← sum_div,← sum_mul,h.left.total]
  rw [expectation_field,div,he,hp]
  unfold avg
  field_simp
  ring

theorem Opt.row_identity [Nonempty X] [Nonempty Y] {f : X → Y → Bool}
    {b : Bool} {e : ℝ} {a : ℕ} (h : Opt (gain f b e a) p q) (he : 0 < e) (x : X) :
    a * (field (bad f b) q x - expectation (bad f b) p q) =
      8*e*(div p-Real.log (p x)) := by
  have ht := h.centered x
  rw [gain_expect h.left h.right,field_gain h.right] at ht
  field_simp at ht
  linarith only [ht]

end LogRank.Signal
