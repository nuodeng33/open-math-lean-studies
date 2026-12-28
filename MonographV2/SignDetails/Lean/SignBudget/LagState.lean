module

public import SignBudget.Model

@[expose] public section

/-!
# Single-product recurrence with affine memory

The register (D) is charged once per time step. Both the memory register
and the finitely many weighted history values are linear readouts.
-/

set_option autoImplicit false

open Polynomial
noncomputable section
namespace SignBudget.Lag

def rate : ℝ := 5/4
def weight (r : ℕ) : ℝ := 1 / (6 * rate^r - 4)
def mass (s : ℕ) : ℝ := 4 * (rate^s - 1)

theorem rate_gt : 1 < rate := by norm_num [rate]
theorem rate_pos : 0 < rate := by linarith [rate_gt]
theorem rate_one : 1 ≤ rate := rate_gt.le

theorem weight_pos (r : ℕ) : 0 < weight r := by
  have h : 1 ≤ rate ^ r := one_le_pow₀ rate_one
  exact one_div_pos.mpr (by linarith)

theorem mass_nonneg (s : ℕ) : 0 ≤ mass s :=
  mul_nonneg (by norm_num) (sub_nonneg.mpr (one_le_pow₀ rate_one))

@[simp] theorem mass_zero : mass 0 = 0 := by simp [mass]

theorem mass_step (s : ℕ) : mass (s+1) = 1 + rate * mass s := by
  unfold mass
  rw [pow_succ]
  unfold rate
  ring

theorem mass_norm (r : ℕ) :
    weight r + (3/4)*weight r*mass r = 1/2 := by
  have h : 1 ≤ rate ^ r := one_le_pow₀ rate_one
  unfold weight mass
  have hn : 6 * rate^r-4 ≠ 0 := by linarith
  field_simp
  ring

theorem weight_lower (r : ℕ) : 1 ≤ weight r * (6 * (2:ℝ)^r) := by
  have h : 1 ≤ rate ^ r := one_le_pow₀ rate_one
  have hpow := pow_le_pow_left₀ rate_pos.le (show rate ≤ 2 by norm_num [rate]) r
  unfold weight
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 6*rate^r-4)]
  linarith

theorem weight_small {b L : ℕ} (hb : L+1 ≤ 2^b) :
    weight (4*b+16) * (32*(L+1 : ℝ)) ≤ 1 := by
  let r := 4*b+16
  have hL : (L:ℝ)+1 ≤ (2:ℝ)^b := by exact_mod_cast hb
  have hg : 16*((2:ℝ)^b) ≤ rate^r := by
    unfold r
    rw [pow_add,pow_mul,mul_comm 16]
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num)
      (show 2 ≤ rate^4 by norm_num [rate]) _)
      (by norm_num [rate]) (by norm_num) (by positivity)
  have hh : 1 ≤ rate ^ r := one_le_pow₀ rate_one
  unfold weight
  rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0 < 6*rate^r-4)]
  linarith [Nat.cast_nonneg (α:=ℝ) L]

structure Registers (R : Type) where
  d : R
  m : R
  hist : ℕ → R

def advance (r : ℕ) (v : Registers ℝ) : Registers ℝ :=
  ⟨1-(1-(2-3*weight r)*v.d+(1-3*weight r)*v.m)^2,
    v.m/2+weight r*v.d+(3/4)*weight r*v.hist r,
    fun s => match s with
      | 0 => 0
      | k+1 => v.d+rate*v.hist k⟩

def orbit (r : ℕ) (x : ℝ) : ℕ → Registers ℝ
  | 0 => ⟨x^2,0,fun _ => 0⟩
  | j+1 => advance r (orbit r x j)

def D (r : ℕ) (x : ℝ) (j : ℕ) := (orbit r x j).d
def M (r : ℕ) (x : ℝ) (j : ℕ) := (orbit r x j).m
def T (r : ℕ) (x : ℝ) (j s : ℕ) := (orbit r x j).hist s
def V (r : ℕ) (x : ℝ) (j : ℕ) :=
  (2-3*weight r)*D r x j-(1-3*weight r)*M r x j
def W (r : ℕ) (x : ℝ) (j : ℕ) := 1-M r x j
def R (r : ℕ) (x : ℝ) (j : ℕ) := 1-D r x j

variable {r j s : ℕ} {x : ℝ}

@[simp] theorem D_zero (r : ℕ) (x : ℝ) : D r x 0 = x^2 := rfl
@[simp] theorem M_zero (r : ℕ) (x : ℝ) : M r x 0 = 0 := rfl
@[simp] theorem T_zero (r j : ℕ) (x : ℝ) : T r x j 0 = 0 := by
  cases j <;> rfl
@[simp] theorem T_start (r s : ℕ) (x : ℝ) : T r x 0 s = 0 := rfl

theorem D_step (r : ℕ) (x : ℝ) (j : ℕ) :
    D r x (j+1) = V r x j * (2-V r x j) := by
  simp only [D,V,M,orbit,advance]
  ring

theorem M_step (r : ℕ) (x : ℝ) (j : ℕ) :
    M r x (j+1) = M r x j / 2 + weight r*D r x j + 3/4*weight r*T r x j r := rfl

theorem T_step (r : ℕ) (x : ℝ) (j s : ℕ) :
    T r x (j+1) (s+1) = D r x j + rate * T r x j s := rfl

theorem R_step (r : ℕ) (x : ℝ) (j : ℕ) :
    R r x (j+1) = ((2-3*weight r)*R r x j-(1-3*weight r)*W r x j)^2 := by
  unfold R W
  rw [D_step,V]
  ring

structure Safe (r : ℕ) (x : ℝ) (j : ℕ) : Prop where
  h0 : 0 ≤ M r x j
  hd : M r x j ≤ D r x j
  h1 : D r x j ≤ 1
  hist : ∀ s, T r x j s ≤ mass s
  mono : Monotone (T r x j)
  control : weight r*T r x j r ≤ M r x j

theorem Safe.dpos (h : Safe r x j) : 0 ≤ D r x j := h.h0.trans h.hd
theorem Safe.mle (h : Safe r x j) : M r x j ≤ 1 := h.hd.trans h.h1
theorem Safe.wpos (h : Safe r x j) : 0 ≤ W r x j := sub_nonneg.mpr h.mle
theorem Safe.wle (h : Safe r x j) : W r x j ≤ 1 := sub_le_self _ h.h0
theorem Safe.rpos (h : Safe r x j) : 0 ≤ R r x j := sub_nonneg.mpr h.h1
theorem Safe.rle (h : Safe r x j) : R r x j ≤ W r x j :=
  sub_le_sub_left h.hd _
theorem Safe.tpos (h : Safe r x j) (s : ℕ) : 0 ≤ T r x j s :=
  (T_zero _ _ _).symm.le.trans (h.mono (Nat.zero_le s))

theorem Safe.m_upper (h : Safe r x j) :
    M r x (j+1) ≤ rate*M r x j + weight r * D r x j := by
  rw [M_step,rate]
  linarith [h.control]

theorem Safe.m_lower (h : Safe r x j) :
    M r x j / 2 + weight r * D r x j ≤ M r x (j+1) := by
  rw [M_step]
  have hp := weight_pos r
  have ht := h.tpos r
  exact le_add_of_nonneg_right (by positivity)

theorem Safe.w_lower (h : Safe r x j) :
    W r x j / 2 ≤ W r x (j+1) := by
  rw [W,W,M_step]
  have hp := weight_pos r
  linarith [mass_norm r, mul_le_mul_of_nonneg_left h.h1 hp.le,
    mul_le_mul_of_nonneg_left (h.hist r) hp.le]

theorem Safe.w_upper (h : Safe r x j) :
    1-rate*(1-W r x j)-weight r*(1-R r x j) ≤ W r x (j+1) := by
  unfold W R
  linarith [h.m_upper]

private theorem cap {c u w : ℝ} (cp : 0 ≤ c) (cs : c ≤ 1/32)
    (hu : 0 ≤ u) (huw : u ≤ w) :
    ((2-3*c)*u-(1-3*c)*w)^2 ≤ w^2 := by
  have h1 := mul_nonneg (show 0 ≤ 2-3*c by linarith) hu
  have h2 := mul_le_mul_of_nonneg_left huw (show 0 ≤ 2-3*c by linarith)
  have h3 := mul_nonneg cp (hu.trans huw)
  rw [← sq_abs, ← sq_abs w]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [abs_of_nonneg (hu.trans huw),abs_le]
  constructor <;> linarith

private theorem cap_affine {c u w : ℝ} (cp : 0 ≤ c) (cs : c ≤ 1/32)
    (hu : 0 ≤ u) (huw : u ≤ w) (hl : 1/2 ≤ w) (hh : w ≤ 1) :
    ((2-3*c)*u-(1-3*c)*w)^2 ≤ 1-rate*(1-w)-c*(1-u) := by
  have hw : 0 < w := by linarith
  have ha : w^2 ≤ 1-rate*(1-w)-c*(1-w) := by
    rw [rate]
    nlinarith
  have hb : ((1-3*c)*w)^2 ≤ 1-rate*(1-w)-c := by
    have h1 : (1-3*c)^2 ≤ 1-4*c := by nlinarith
    rw [mul_pow,rate]
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg w)
    have h3 := mul_le_mul_of_nonneg_left (show 1/4 ≤ w^2 by nlinarith) cp
    nlinarith
  apply le_of_mul_le_mul_left _ hw
  have h₁ := mul_le_mul_of_nonneg_left ha hu
  have h₂ := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr huw)
  have h₃ := mul_nonneg (mul_nonneg (sq_nonneg (2-3*c)) hw.le)
    (mul_nonneg hu (sub_nonneg.mpr huw))
  linarith

theorem Safe.r_step (h : Safe r x j) (hc : weight r ≤ 1/32) :
    R r x (j+1) ≤ (W r x j)^2 := by
  rw [R_step]
  exact cap (weight_pos r).le hc h.rpos h.rle

theorem Safe.succ (h : Safe r x j) (hc : weight r ≤ 1/32) : Safe r x (j+1) := by
  have hp := weight_pos r
  have hd := h.dpos
  have hm := h.h0
  constructor
  · exact le_trans (by positivity) h.m_lower
  · suffices R r x (j+1) ≤ W r x (j+1) by
      unfold R W at this
      linarith
    rcases le_total (W r x j) (1/2) with hlow|hhigh
    · exact le_trans (h.r_step hc) (le_trans (by nlinarith [h.wpos]) h.w_lower)
    · rw [R_step]
      exact le_trans (cap_affine hp.le hc h.rpos h.rle hhigh h.wle) h.w_upper
  · have h0 : 0 ≤ R r x (j+1) := by rw [R_step]; exact sq_nonneg _
    exact sub_nonneg.mp h0
  · intro s
    cases s with
    | zero => simp
    | succ s =>
      rw [T_step,mass_step]
      exact add_le_add h.h1 (mul_le_mul_of_nonneg_left (h.hist s) rate_pos.le)
  · apply monotone_nat_of_le_succ
    intro s
    cases s with
    | zero =>
      rw [T_zero,T_step,T_zero,mul_zero,add_zero]
      exact hd
    | succ s =>
      rw [T_step,T_step]
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (h.mono (Nat.le_succ s)) rate_pos.le) _
  · have ht : T r x (j+1) r ≤ D r x j + rate*T r x j r := by
      have haux : ∀ v, T r x (j+1) v ≤ D r x j + rate*T r x j v := by
        intro v
        cases v with
        | zero => simpa using hd
        | succ v =>
          rw [T_step]
          exact add_le_add_right
            (mul_le_mul_of_nonneg_left (h.mono (Nat.le_succ v)) rate_pos.le) _
      exact haux r
    rw [M_step]
    have h₁ := mul_le_mul_of_nonneg_left ht hp.le
    rw [rate] at h₁
    linarith [h.control]

theorem safe {r : ℕ} (hc : weight r ≤ 1/32) {x : ℝ} (hx : |x| ≤ 1)
    (j : ℕ) : Safe r x j := by
  induction j with
  | zero =>
    constructor
    · simp
    · rw [M_zero,D_zero]; exact sq_nonneg _
    · rw [D_zero, ← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hx
    · intro s
      rw [T_start]
      exact mass_nonneg _
    · exact monotone_const
    · simp
  | succ j ih => exact ih.succ hc


end SignBudget.Lag
