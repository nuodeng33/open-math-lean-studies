module

public import LogRank.SquareSlotScales

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

variable {Z : Type} [Fintype Z] {d : ℕ}

def stage (v : Key Z d → ℝ) (j : ℕ) : Op Z d :=
  (shrink_exists (hankel v) (reg_pos j)).choose

theorem stage_shrink (v : Key Z d → ℝ) (j : ℕ) :
    Shrink (hankel v) (reg j) (stage v j) :=
  (shrink_exists (hankel v) (reg_pos j)).choose_spec

theorem stage_probe (v : Key Z d → ℝ) (j : ℕ) :
    Probe v (amp j) (stage v j) := by
  have h := stage_shrink v j
  refine ⟨h.short,?_⟩
  simpa only [reg,inv_inv] using shrink_factor h

theorem stage_transition (v : Key Z d → ℝ) (j : ℕ) :
    ∃ P, FilterStep (hankel v) (reg j) P ∧ stage v (j+1)*P = stage v j :=
  step_factor (stage_shrink v j) (stage_shrink v (j+1)) (reg_decr j)

def controlled (v f : Key Z d → ℝ) (N : ℕ) (X : ℝ) : Prop :=
  ∀ s, s ≤ d → ∀ j, j ≤ N → en (read (stage v j) f s) ≤ wt j * X

def higher (v f : Key Z d → ℝ) (N s : ℕ) (A : ℝ) : Prop :=
  ∀ t, s < t → t ≤ d → ∀ j, j ≤ N → en (read (stage v j) f t) ≤ wt j * A

theorem pair_bound {X A : ℝ} {N s : ℕ} {v f : Key Z d → ℝ}
    (hx : controlled v f N X) (ha : higher v f N s A) (hd : s+s ≤ d)
    (p : Pattern (s+s)) (hp : s < p.l ∨ s < p.r) (j : ℕ) (hj : j ≤ N) :
    en (read (stage v j) f p.l)*en (read (stage v j) f p.r) ≤ amp j*(X*A) := by
  have hl := p.limits.1.trans hd
  have hr := p.limits.2.1.trans hd
  rcases hp with hp|hp
  · exact (mul_le_mul (ha _ hp hl j hj) (hx _ hr j hj) (en_nn _)
      ((en_nn _).trans (ha _ hp hl j hj))).trans_eq (by rw [amp]; ring)
  exact (mul_le_mul (hx _ hl j hj) (ha _ hp hr j hj) (en_nn _)
      ((en_nn _).trans (hx _ hl j hj))).trans_eq (by rw [amp]; ring)

def cutFee (d : ℕ) : ℝ := (4^d)^d
def routeFee (d : ℕ) : ℝ := (4*((d:ℝ)+1))^(d+1)
def fee (d : ℕ) : ℝ := routeFee d * (cutFee d)^2

theorem cutFee_ge (d : ℕ) : 1 ≤ cutFee d :=
  one_le_pow₀ (one_le_pow₀ (by norm_num))

theorem routeFee_ge (d : ℕ) : 1 ≤ routeFee d :=
  one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) d; linarith)

theorem route_fee (d : ℕ) : routeFee d ≤ fee d :=
  le_mul_of_one_le_right (zero_le_one.trans (routeFee_ge d)) (one_le_pow₀ (cutFee_ge d))

theorem fee_ge (d : ℕ) : 1 ≤ fee d := (routeFee_ge d).trans (route_fee d)

theorem route_le {n d : ℕ} (h : n ≤ d) : (4*((d:ℝ)+1))^(n+1) ≤ routeFee d :=
  pow_le_pow_right₀ (by have := Nat.cast_nonneg (α := ℝ) d; linarith) (Nat.succ_le_succ h)

theorem direct_le {n d : ℕ} (h : n ≤ d) : ((d:ℝ)+1)^n ≤ fee d := by
  have hz := Nat.cast_nonneg (α := ℝ) d
  refine (pow_le_pow_left₀ (by positivity) (by linarith : (d:ℝ)+1 ≤ 4*(d+1)) n).trans ?_
  exact (pow_le_pow_right₀ (by linarith) (by omega : n ≤ d+1)).trans (route_fee d)

theorem read_cap {f : Key Z d → ℝ} {H : Op Z d} (hh : Moment.Contractive H)
    (hf : en f ≤ 1) {n : ℕ} (hn : n ≤ d) :
    en (read H f n) ≤ cutFee d := by
  exact ((read_bound hh f n).trans (mul_le_of_le_one_right (by positivity) hf)).trans
    (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hn)

end LogRank.Square
