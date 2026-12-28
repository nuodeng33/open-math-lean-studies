module

public import LogRank.SquareSlotMax

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

variable {Z : Type} [Fintype Z] {d s N : ℕ} {v f : Key Z d → ℝ} {X ε : ℝ}

theorem divide_price (X : ℝ) (d s : ℕ) :
    stepPrice d (s+s) * (X^2 / (price d s * stepPrice d (s+s))) = X^2 / price d s := by
  have h₁ := price_pos d s
  have h₂ : 0 < stepPrice d (s+s) := zero_lt_one.trans_le (step_ge d (s+s))
  field_simp

theorem major.discard (h : major v f N X) (hv : central v) (hf : en f ≤ 1)
    (he : 0 < ε) (hN : 1 ≤ amp N * ε) (hd : s+s ≤ d)
    (p : Pattern (s+s)) (hp : s < p.l ∨ s < p.r) (j : ℕ) (hj : j ≤ N) :
    en (raw (stage v j) p f f) ≤
    130 * amp j * (basePrice d * ε + X^2 / price d s) := by
  have hl := p.limits.1.trans hd
  have hr := p.limits.2.1.trans hd
  have hb := price_pos d s
  have ha := amp_pos j
  have hp0 : 0 ≤ basePrice d := zero_le_one.trans (basePrice_ge d)
  rcases p.limits.2.2.eq_or_lt with hh|hh
  · rw [unshared_en _ _ hh.symm]
    apply (h.pair hl hr hb (tilt_gap hh.le hp d) j hj).trans
    exact mul_le_mul (by linarith) (le_add_of_nonneg_left (by positivity))
      (by positivity) (by positivity)
  let e := fee d * ε + X^2 / (price d s * stepPrice d (s+s))
  have ht : 0 < stepPrice d (s+s) := zero_lt_one.trans_le (step_ge _ _)
  have hf0 : 0 ≤ fee d := zero_le_one.trans (fee_ge _)
  have ht' : 0 ≤ e := by unfold e; positivity
  have hN' : fee d ≤ amp N * e := by
    have haN := amp_pos N
    apply le_trans (le_mul_of_one_le_right hf0
      hN)
    rw [← mul_assoc,mul_comm (fee d),mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) haN.le
  have hu (m) (hm : m ≤ N) :
      en (read (stage v m) f p.l) * en (read (stage v m) f p.r) ≤ amp m * e :=
    (h.pair hl hr (mul_pos hb ht) (tilt_shared hh d) m hm).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (amp_pos _).le)
  refine (local_discard hv hf hd ht' hN' p hu j hj).trans ?_
  rw [mul_right_comm (130:ℝ),mul_assoc (130*amp j)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold e
  rw [mul_add,divide_price,← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (step_le hd) hf0) he.le) le_rfl

/-- Only the even slot counts of a fixed, finite sequence of probes are required. -/
def Window (f v : Key Z d → ℝ) (k N : ℕ) (ε : ℝ) : Prop :=
  ∀ s, 1 ≤ s → s ≤ k → ∀ j ≤ N,
    en (read (stage v j) (concat f f) (s+s)) ≤ basePrice d * amp j * ε

theorem window_of_tiny (hf : en f ≤ 1) (he : 0 < ε) (h : Tiny f v ε)
    {k : ℕ} (hk : k+k ≤ d) (N : ℕ) : Window f v k N ε := by
  intro s hs hsk j _
  exact (square_bound hf he h j (s+s) (by omega) (by omega)).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (basePrice_sq _) (amp_pos _).le) he.le)

end LogRank.Square
