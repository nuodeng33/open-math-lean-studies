module

public import SignBudget.AsymExplicit
public import SignBudget.Gap
public import SignBudget.LaggedGap

@[expose] public section

/-!
# Explicit two-stage bounds for the full multiplication model

Three initial budget choices lead to the same final bound. The
ordinary rescaled cubic is used only for a short transition in the
Chebyshev and delayed-memory variants.
-/

set_option autoImplicit false
open Set Polynomial
noncomputable section
namespace SignBudget.Concrete

open Amplifier

def scaled (s : ℝ) : Poly := cubic.comp (C s*X)

theorem scaled_feasible (s : ℝ) : Feasible 2 (scaled s) := by
  have h : Feasible 0 (C s*X) := ⟨_,Built.start,scale _ Built.start.x_mem⟩
  exact h.comp cubic_feasible

private theorem low_increasing {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) :
    c x ≤ c y := by
  have hp := hx.trans h
  have hm : 0 ≤ 3-x^2-x*y-y^2 := by
    nlinarith [mul_le_mul h hy hp (by linarith : 0 ≤ y)]
  unfold c
  linarith [mul_nonneg (sub_nonneg.mpr h) hm]

private theorem high_decreasing {x y : ℝ} (hx : 1 ≤ x) (h : x ≤ y) : c y ≤ c x := by
  have hp : 0 ≤ x := by linarith
  have hm : 0 ≤ x^2+x*y+y^2-3 := by nlinarith [mul_le_mul_of_nonneg_left h hp]
  unfold c
  linarith [mul_nonneg (sub_nonneg.mpr h) hm]

theorem scaled_moves {s a b : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a)
    (hl : b ≤ c (s*a)) (hu : b ≤ c s) : Moves (scaled s) a b := by
  intro x hx
  have hx' := ha.trans hx.1
  have hp := mul_nonneg hs hx'
  have h₁ : b ≤ c (s*x) := by
    rcases le_total (s*x) 1 with h|h
    · exact hl.trans (low_increasing (mul_nonneg hs ha) (mul_le_mul_of_nonneg_left hx.1 hs) h)
    · exact hu.trans (high_decreasing h (mul_le_of_le_one_right hs hx.2))
  have h₂ : c (s*x) ≤ 1 := by
    linarith [c_error (s*x),show 0 ≤ (1-s*x)^2*(2+s*x) by positivity]
  simp only [scaled,eval_comp,eval_mul,eval_C,eval_X,mul_neg,(cubic_eval (s*x)).1,
    (cubic_eval (s*x)).2]
  exact ⟨⟨h₁,h₂⟩,⟨h₁,h₂⟩⟩

def cut : ℝ := 5/32
def start : ℝ := 103/108

theorem enlarge {a : ℝ} (ha : 0 ≤ a) :
    Moves (scaled (67/40)) a (min cut (5/2*a)) := by
  have hall : Moves (scaled (67/40)) (1/16) cut := by
    apply scaled_moves <;> norm_num [cut,c]
  rcases le_total (1/16) a with h|h
  · rw [min_eq_left (show cut ≤ 5/2*a by unfold cut;linarith)]
    exact hall.restrict h
  · apply scaled_moves (by norm_num) ha
    · apply le_trans (min_le_right _ _)
      have h₂ := pow_le_pow_left₀ ha h 2
      have hm := mul_le_mul_of_nonneg_left h₂ ha
      unfold c
      linarith
    · apply le_trans (min_le_left _ _)
      norm_num [cut,c]

theorem enlarge_n (n : ℕ) {δ : ℝ} (hd : 0 ≤ δ) :
    ∃ P, Feasible (2*n) P ∧ Moves P δ (min cut ((5/2)^n*δ)) := by
  induction n with
  | zero =>
    rw [pow_zero,one_mul]
    exact ⟨X,x_free,x_moves.restrict (min_le_right _ _)⟩
  | succ n ih =>
    obtain ⟨P,hP,hm⟩ := ih
    rw [Nat.mul_succ]
    have hc : 0 ≤ cut := by norm_num [cut]
    have he := hm.comp (enlarge (by positivity))
    have hg : min cut (5/2*min cut ((5/2)^n*δ)) = min cut ((5/2)^(n+1)*δ) := by
      rw [pow_succ]
      rcases le_total cut ((5/2)^n*δ) with h|h
      · rw [min_eq_left h, min_eq_left (by linarith), min_eq_left (by linarith)]
      · rw [min_eq_right h]
        ring_nf
    rw [hg] at he
    exact ⟨_,hP.comp (scaled_feasible _),he⟩

theorem bridge : ∃ P, Feasible 6 P ∧ Moves P cut start := by
  have h₁ : Moves (scaled (1594/1000)) cut (365/1000) := by
    apply scaled_moves <;> norm_num [c,cut]
  have h₂ : Moves (scaled (1414/1000)) (365/1000) (704/1000) := by
    apply scaled_moves <;> norm_num [c]
  have h₃ : Moves (scaled (1167/1000)) (704/1000) start := by
    apply scaled_moves <;> norm_num [c,start]
  exact ⟨_,((scaled_feasible _).comp (scaled_feasible _)).comp (scaled_feasible _),
    (h₁.comp h₂).comp h₃⟩

theorem prepare (n : ℕ) {δ : ℝ} (hd : 0 ≤ δ) (hn : 5/32 ≤ (5/2)^n*δ) :
    ∃ P, Feasible (2*n+6) P ∧ Moves P δ start := by
  obtain ⟨P,hP,h⟩ := enlarge_n n hd
  change cut ≤ _ at hn
  rw [min_eq_left hn] at h
  obtain ⟨Q,hQ,hq⟩ := bridge
  exact ⟨_,hP.comp hQ,h.comp hq⟩

/-- The three alternative costs to reach the same fixed gap. -/
def directCost (n : ℕ) := 2*n+6

def chebCost (L : ℕ) :=
  let b := Nat.clog 2 (L-12)
  L-12+12*b+b^2/4+22

def lagCost (L : ℕ) :=
  let b := Nat.clog 2 (L+1)
  let p := Nat.clog 2 (16*(4*b+18)^2)
  L+4*p^2+57*p+70

def bestCost (n L : ℕ) := min (directCost n) (min (chebCost L) (lagCost L))

theorem prepare_cheb (L : ℕ) {δ : ℝ} (hd : ((2:ℝ)^L)⁻¹ ≤ δ) :
    ∃ P, Feasible (chebCost L) P ∧ Moves P δ start := by
  let b := Nat.clog 2 (L-12)
  have hb : L ≤ 12 + 2^b := by
    have h : L-12 ≤ 2^b := Nat.le_pow_clog (by decide) _
    omega
  obtain ⟨P,hP,h⟩ := gap_to_constant L b hd hb
  obtain ⟨Q,hQ,hq⟩ := prepare 8 (by norm_num : (0:ℝ) ≤ (2^13)⁻¹) (by norm_num)
  exact ⟨_,hP.comp hQ,h.comp hq⟩

theorem prepare_lag (L : ℕ) {δ : ℝ} (hd : ((2:ℝ)^L)⁻¹ ≤ δ) :
    ∃ P, Feasible (lagCost L) P ∧ Moves P δ start := by
  let b := Nat.clog 2 (L+1)
  let p := Nat.clog 2 (16*(4*b+18)^2)
  obtain ⟨P,hP,h⟩ := gap_lagged L b p hd
    (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)
  obtain ⟨Q,hQ,hq⟩ := prepare 5 (by norm_num : (0:ℝ) ≤ (2^9)⁻¹) (by norm_num)
  have he (a : ℕ) : a+70 = a+54+(2*5+6) := by omega
  change ∃ P, Feasible (L+4*p^2+57*p+70) P ∧ Moves P δ start
  rw [he]
  exact ⟨_,hP.comp hQ,h.comp hq⟩

private theorem cheaper {δ : ℝ} {m n : ℕ}
    (h : ∃ P, Feasible m P ∧ Moves P δ start)
    (h' : ∃ Q, Feasible n Q ∧ Moves Q δ start) :
    ∃ P, Feasible (min m n) P ∧ Moves P δ start := by
  rcases le_total m n with hm|hn
  · rwa [min_eq_left hm]
  · rwa [min_eq_right hn]

theorem prepare_best (n L : ℕ) {δ : ℝ} (hd : ((2:ℝ)^L)⁻¹ ≤ δ)
    (hn : 5/32 ≤ (5/2)^n*δ) :
    ∃ P, Feasible (bestCost n L) P ∧ Moves P δ start :=
  cheaper (prepare n (le_trans (by positivity) hd) hn)
    (cheaper (prepare_cheb L hd) (prepare_lag L hd))

def accuracy (k : ℕ) : ℝ := (25/54)*(1/10)^(60^k)

theorem uniform_bound {m k M : ℕ} {δ : ℝ}
    (hp : ∃ P, Feasible m P ∧ Moves P δ start) (hm : m+8*k ≤ M) :
    E M δ ≤ accuracy k := by
  obtain ⟨P,hP,h⟩ := hp
  obtain ⟨Q,hQ,hq⟩ := Asymmetric.explicit_iterate k
    (by norm_num [start] : start ≤ 1) (by norm_num [start])
  have he : Asymmetric.tailError k start = accuracy k := by
    unfold Asymmetric.tailError accuracy
    rw [show 54/25*(1-start) = 1/10 by norm_num [start]]
  rw [he] at hq
  have hu : 1-accuracy k ≤ 1 := sub_le_self _ (by unfold accuracy;positivity)
  have hb := E_le ((hP.comp hQ).mono hm) ((h.comp hq).fits hu)
  rwa [sub_sub_cancel] at hb

/-- The direct bound needs only the gap inequality with base 5/2. -/
theorem direct (n k : ℕ) {δ : ℝ} (hd : 0 ≤ δ) (hn : 5/32 ≤ (5/2)^n*δ) :
    E (directCost n+8*k) δ ≤ accuracy k :=
  uniform_bound (prepare n hd hn) le_rfl

/-- This version has a leading coefficient of one in the dyadic
small-gap budget, with overhead quadratic in a second logarithm. -/
theorem lagged (L k : ℕ) {δ : ℝ} (hd : ((2:ℝ)^L)⁻¹ ≤ δ) :
    E (lagCost L+8*k) δ ≤ accuracy k :=
  uniform_bound (prepare_lag L hd) le_rfl

theorem chebyshev (L k : ℕ) {δ : ℝ} (hd : ((2:ℝ)^L)⁻¹ ≤ δ) :
    E (chebCost L+8*k) δ ≤ accuracy k :=
  uniform_bound (prepare_cheb L hd) le_rfl

/-- A bound for every budget at or above the cheapest setup cost.
Take n and L to be the least natural numbers satisfying their two
elementary inequalities. -/
theorem concrete (M n L : ℕ) {δ : ℝ} (hd : ((2:ℝ)^L)⁻¹ ≤ δ)
    (hn : 5/32 ≤ (5/2)^n*δ) (hM : bestCost n L ≤ M) :
    E M δ ≤ accuracy ((M-bestCost n L)/8) :=
  uniform_bound (prepare_best n L hd hn) (by omega)

end SignBudget.Concrete
