module

public import LogRank.Width
public import LogRank.RowCodesReduced
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
Compare the real-exponent log-rank statement with a uniform natural
bit budget. In particular the polynomial is independent of both domains.
-/

@[expose] public section
set_option autoImplicit false

namespace LogRank
open LogRankConjecture

/-- The proposition of the Formal Conjectures log-rank problem. -/
def Claim : Prop :=
  ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
    (detCommComplexity f : ℝ) ≤ C * (Real.logb 2 (commMatrix f).rank) ^ c + C

def height (r : ℕ) : ℕ := Nat.log 2 r + 1

theorem height_pos (r : ℕ) : 0 < height r := Nat.succ_pos _

theorem lt_two_height (r : ℕ) : r < 2 ^ height r :=
  Nat.lt_pow_succ_log_self (by decide) r

def PolyCost : Prop :=
  ∃ A p : ℕ, ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
    Computes f (A * height (bitMatrix f).rank ^ p)

theorem height_mono {r s : ℕ} (h : r ≤ s) : height r ≤ height s :=
  Nat.succ_le_succ (Nat.log_mono_right h)

theorem height_succ (r : ℕ) : height (r+1) ≤ height r + 1 := by
  have h : r + 1 ≤ 2 ^ height r := lt_two_height r
  have := Nat.log_mono_right (b := 2) h
  rw [Nat.log_pow (by decide)] at this
  exact Nat.succ_le_succ this

private theorem L_nonneg (r : ℕ) : 0 ≤ Real.logb 2 (r : ℝ) := by
  cases r with
  | zero => simp
  | succ r => exact Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.succ_pos r)

theorem log_height (r : ℕ) : Real.logb 2 r < height r ∧
    (height r : ℝ) ≤ Real.logb 2 r + 1 := by
  have h : ⌊Real.logb 2 r⌋₊ = Nat.log 2 r := by
    simpa using Real.natFloor_logb_natCast 2 r
  unfold height
  rw [← h, Nat.cast_add, Nat.cast_one]
  exact ⟨Nat.lt_floor_add_one _, add_le_add (Nat.floor_le (L_nonneg r)) le_rfl⟩

private theorem logpow_le (r p : ℕ) {c : ℝ} (hc : 0 ≤ c) (hp : c ≤ p) :
    (Real.logb 2 r) ^ c ≤ (height r : ℝ) ^ p := by
  have h : (1 : ℝ) ≤ height r := by exact_mod_cast height_pos r
  rw [← Real.rpow_natCast]
  exact (Real.rpow_le_rpow (L_nonneg r) (log_height r).1.le hc).trans
    (Real.rpow_le_rpow_of_exponent_le h hp)

private theorem heightpow_le (r p : ℕ) :
    (height r : ℝ) ^ p ≤ 2 ^ p * ((Real.logb 2 r) ^ (p+1) + 1) := by
  have h := (log_height r).2
  have hn := L_nonneg r
  by_cases h1 : 1 ≤ Real.logb 2 r
  · calc
      _ ≤ (2 * Real.logb 2 r) ^ p :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left
          ((pow_le_pow_right₀ h1 (Nat.le_succ p)).trans (le_add_of_nonneg_right zero_le_one))
          (by positivity)
  · calc
      _ ≤ (2 : ℝ) ^ p := pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (by positivity))

theorem claim_iff_polyCost : Claim ↔ PolyCost := by
  constructor
  · rintro ⟨C, hC, c, hc, h⟩
    obtain ⟨A, hA⟩ := exists_nat_gt C
    obtain ⟨p, hp⟩ := exists_nat_gt c
    refine ⟨A + A, p, fun X Y _ _ f => (computes_iff f).mpr ?_⟩
    let r := (bitMatrix f).rank
    have hpow := logpow_le r p hc.le hp.le
    have h1 : (1 : ℝ) ≤ height r := by exact_mod_cast height_pos r
    have h2 : C ≤ (A : ℝ) * height r ^ p :=
      hA.le.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1))
    have h3 : C * Real.logb 2 r ^ c ≤ (A : ℝ) * height r ^ p :=
      (mul_le_mul_of_nonneg_left hpow hC.le).trans
        (mul_le_mul_of_nonneg_right hA.le (by positivity))
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, add_mul]
    exact (h X Y f).trans (add_le_add h3 h2)
  · rintro ⟨A, p, h⟩
    refine ⟨((A : ℝ) + 1) * 2 ^ p, by positivity, ((p+1 : ℕ) : ℝ), by positivity,
      fun X Y _ _ f => ?_⟩
    let r := (bitMatrix f).rank
    rw [matrix_eq, Real.rpow_natCast, ← mul_add_one]
    have hd := (h X Y f).cost_le
    calc
      _ ≤ (A : ℝ) * height r ^ p := by exact_mod_cast hd
      _ ≤ ((A : ℝ) + 1) * (2 ^ p * (Real.logb 2 r ^ (p+1) + 1)) :=
        mul_le_mul (le_add_of_nonneg_right zero_le_one) (heightpow_le r p)
          (by positivity) (by positivity)
      _ = _ := (mul_assoc ..).symm

end LogRank

namespace LogRankConjecture

/-- The textbook lower bound. The convention for the logarithm makes it
valid even for zero rank. -/
private theorem log_lower_bound_small {X Y : Type} [Fintype X] [Fintype Y]
    (f : X → Y → Bool) :
    Real.logb 2 (commMatrix f).rank ≤ (detCommComplexity f : ℝ) := by
  by_cases h : (commMatrix f).rank = 0
  · simp [h]
  have hpos : 0 < ((commMatrix f).rank : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  apply (Real.logb_le_iff_le_rpow (by norm_num) hpos).2
  rw [Real.rpow_natCast, LogRank.matrix_eq]
  exact_mod_cast (LogRank.computes_min f).rank_le

/-- Relabel each input in a finite type of the lowest universe.
The protocol can be pulled back in both directions without changing its depth. -/
theorem log_lower_bound_all {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y → Bool) :
    Real.logb 2 (commMatrix f).rank ≤ (detCommComplexity f : ℝ) := by
  let e := Fintype.equivFin X
  let g := Fintype.equivFin Y
  let F := fun i j => f (e.symm i) (g.symm j)
  have hnonempty : {d : ℕ | ∃ P : Protocol X Y, P.eval = f ∧ P.depth ≤ d}.Nonempty := by
    obtain ⟨P, he, _⟩ := LogRank.computes_min F
    obtain ⟨Q, _, hq⟩ := LogRank.pull_protocol P e g
    refine ⟨Q.depth, Q, ?_, le_rfl⟩
    funext x y
    simp only [hq, he, F, Equiv.symm_apply_apply]
  obtain ⟨P, he, hd⟩ := Nat.sInf_mem hnonempty
  obtain ⟨Q, hq, hQ⟩ := LogRank.pull_protocol P e.symm g.symm
  have hcost : detCommComplexity F ≤ detCommComplexity f :=
    (show LogRank.Computes F (detCommComplexity f) from
      ⟨Q, by rw [he] at hQ; exact funext fun x => funext (hQ x), hq.trans_le hd⟩).cost_le
  have hr : (commMatrix F).rank = (commMatrix f).rank :=
    (commMatrix f).rank_submatrix e.symm g.symm
  rw [← hr]
  exact (log_lower_bound_small F).trans (Nat.cast_le.mpr hcost)

theorem log_lower_bound {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y → Bool) (_hf : ∃ x y, f x y = true) :
    Real.logb 2 (commMatrix f).rank ≤ (detCommComplexity f : ℝ) := log_lower_bound_all f

end LogRankConjecture
