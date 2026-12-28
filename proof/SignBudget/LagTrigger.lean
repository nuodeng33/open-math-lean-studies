module

public import SignBudget.LagState

@[expose] public section

/-!
# The first scale at which the recurrence leaves zero
-/

set_option autoImplicit false
noncomputable section
namespace SignBudget.Lag

variable {r j L : ℕ} {x : ℝ}

theorem Safe.vbounds (h : Safe r x j) (hc : weight r ≤ 1/32) :
    D r x j ≤ V r x j ∧ V r x j ≤ 2*D r x j := by
  unfold V
  have hp := weight_pos r
  have hm := h.h0
  have hd := h.dpos
  have he := mul_nonneg (show 0 ≤ 1-3*weight r by linarith)
    (sub_nonneg.mpr h.hd)
  constructor
  · linarith
  · linarith [mul_nonneg hp.le hd, mul_nonneg
      (show 0 ≤ 1-3*weight r by linarith) hm]

theorem Safe.d_step_upper (h : Safe r x j) (hc : weight r ≤ 1/32) :
    D r x (j+1) ≤ 4*D r x j := by
  rw [D_step]
  nlinarith [(h.vbounds hc).2,sq_nonneg (V r x j)]

theorem d_upper (hc : weight r ≤ 1/32) (hx : |x| ≤ 1) (j : ℕ) :
    D r x j ≤ (4:ℝ)^j * x^2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ]
    exact ((safe hc hx j).d_step_upper hc).trans (by linarith)

private theorem before_step (h : Safe r x j) (hc : weight r ≤ 1/32)
    (hd : D r x j < 1/16) (hm : M r x j ≤ 2*weight r*D r x j) :
    2*D r x j ≤ D r x (j+1) ∧
    4*D r x j*(1-5/2*weight r-D r x j) ≤ D r x (j+1) := by
  have hv : (2-5*weight r)*D r x j ≤ V r x j := by
    unfold V
    linarith [mul_nonneg (weight_pos r).le h.h0]
  have h₀ := h.dpos
  have h₁ := h.vbounds hc
  have hs := pow_le_pow_left₀ (h₀.trans h₁.1) h₁.2 2
  rw [D_step]
  have hmain : 4*D r x j*(1-5/2*weight r-D r x j) ≤
      V r x j*(2-V r x j) := by linarith
  exact ⟨le_trans (by nlinarith) hmain,hmain⟩

theorem before_trigger (hc : weight r ≤ 1/32) (hx : |x| ≤ 1)
    (j : ℕ) (hj : ∀ i, i < j → D r x i < 1/16) :
    M r x j ≤ 2*weight r*D r x j ∧
    4^j * x^2 * (1-5/2*weight r*j-D r x j) ≤ D r x j := by
  induction j with
  | zero =>
    rw [M_zero,D_zero,Nat.cast_zero,pow_zero]
    have hp := weight_pos r
    constructor
    · positivity
    · nlinarith [sq_nonneg (x^2)]
  | succ j ih =>
    obtain ⟨hm,hl⟩ := ih fun i hi => hj i (by omega)
    have h := safe hc hx j
    have hp := weight_pos r
    have hd := hj j (by omega)
    have ⟨h₂,h₄⟩ := before_step h hc hd hm
    constructor
    · have hu := h.m_upper
      rw [rate] at hu
      linarith [mul_le_mul_of_nonneg_left h₂ hp.le,mul_nonneg hp.le h.dpos]
    · have ha : 0 ≤ 1-5/2*weight r-D r x j := by linarith
      have hb : 0 ≤ 5/2*weight r*j + D r x j := by
        have := h.dpos
        positivity
      have hfactor : 1-5/2*weight r*(↑(j+1) : ℝ)-D r x (j+1) ≤
          (1-5/2*weight r*j-D r x j)*(1-5/2*weight r-D r x j) := by
        rw [Nat.cast_add,Nat.cast_one]
        linarith [mul_nonneg hb (add_nonneg
          (show 0 ≤ 5/2*weight r by positivity) h.dpos)]
      have h₁ := mul_le_mul_of_nonneg_right hl ha
      have h₃ := mul_le_mul_of_nonneg_left hfactor
        (show 0 ≤ (4:ℝ)^j*x^2 by positivity)
      rw [pow_succ]
      linarith

theorem trigger_guard (hc : weight r*(32*(L+1:ℝ)) ≤ 1) :
    weight r ≤ 1/32 := by
  linarith [mul_nonneg (weight_pos r).le (Nat.cast_nonneg (α := ℝ) L)]

theorem small_d_lower (hc : weight r*(32*(L+1:ℝ)) ≤ 1) (hx : |x| ≤ 1)
    (j : ℕ) (hj : ∀ i, i ≤ j → D r x i < 1/16) (hL : j ≤ L) :
    ((2:ℝ)^j * |x|)^2 / 2 ≤ D r x j := by
  have h := (before_trigger (trigger_guard hc) hx j fun i hi => hj i hi.le).2
  have hj' := hj j le_rfl
  have hc' : weight r * j ≤ 1/32 := by
    have hjL : (j:ℝ) ≤ L := by exact_mod_cast hL
    linarith [weight_pos r, mul_le_mul_of_nonneg_left hjL (weight_pos r).le]
  have hfactor : (1:ℝ)/2 ≤ 1-5/2*weight r*j-D r x j := by linarith
  rw [mul_pow,sq_abs, ← pow_mul,mul_comm j,pow_mul,show (2:ℝ)^2=4 by norm_num]
  linarith [mul_le_mul_of_nonneg_left hfactor
    (show 0 ≤ (4:ℝ)^j*x^2 by positivity)]

structure Band (L : ℕ) (x : ℝ) : Prop where
  lower : ((2:ℝ)^L)⁻¹ ≤ |x|
  upper : |x| ≤ 1

structure Trigger (r L : ℕ) (x : ℝ) (t : ℕ) : Prop where
  bound : t ≤ L
  hit : 1/16 ≤ D r x t
  early : ∀ j, j < t → D r x j < 1/16
  lo : 1/4 ≤ (2:ℝ)^t * |x|
  hi : (2:ℝ)^t * |x| ≤ 1

theorem first_trigger (hc : weight r*(32*(L+1:ℝ)) ≤ 1)
    (hx : Band L x) : ∃ t, Trigger r L x t := by
  have hit : ∃ i : ℕ, i ≤ L ∧ 1/16 ≤ D r x i := by
    by_contra! h
    have he := small_d_lower hc hx.upper L h le_rfl
    have hL := (inv_le_iff_one_le_mul₀ (by positivity : (0:ℝ)<2^L)).mp hx.lower
    nlinarith [h L le_rfl]
  classical
  let t := Nat.find hit
  have ht : t ≤ L ∧ 1/16 ≤ D r x t := Nat.find_spec hit
  have hs : ∀ i, i < t → D r x i < 1/16 := by
    intro i hi
    exact lt_of_not_ge fun h => Nat.find_min hit hi ⟨hi.le.trans ht.1,h⟩
  refine ⟨t, ht.1, ht.2, hs, ?_, ?_⟩
  · have hu : 1/16 ≤ ((2:ℝ)^t*|x|)^2 := by
      rw [mul_pow,sq_abs,←pow_mul,mul_comm t,pow_mul,show (2:ℝ)^2=4 by norm_num]
      exact ht.2.trans (d_upper (trigger_guard hc) hx.upper t)
    nlinarith [show 0 ≤ (2:ℝ)^t*|x| by positivity]
  · cases het : t with
    | zero => simpa using hx.upper
    | succ i =>
      have he := small_d_lower hc hx.upper i
        (fun j hj => hs j (by omega)) (by omega)
      rw [pow_succ]
      nlinarith [hs i (by omega)]

end SignBudget.Lag
