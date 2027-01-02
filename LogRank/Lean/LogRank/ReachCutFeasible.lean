module

public import LogRank.ReachCutBase
public import LogRank.PaneScaleIndex
public import LogRank.PaneScaleLog

/-! Exact perfect powers and a logarithmic rank criterion, without rounding the test scale. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ReachCut

open Finset Real Matrix Jet Moment
open scoped Classical

variable {K e q r r₀ d p t g B a : ℕ}

def step (d : ℕ) := 8*d^2

def floorBase (d : ℕ) := PaneScale.bottom d + (2^PaneScale.width d)^53000

def factor (d : ℕ) : ℝ := PaneScale.factor (step d) (PaneScale.width d * 16)

def entry (d p : ℕ) := PaneScale.bottom d + (2^PaneScale.width d)^(slots p)

theorem step_pos (hd : 1000000 ≤ d) : 0 < step d := by
  unfold step
  positivity

theorem factor_pos (hd : 1000000 ≤ d) : 0 < factor d :=
  PaneScale.factor_pos (step_pos hd) (Nat.mul_pos ((by decide : 0 < 8).trans_le
    (PaneScale.width_large d)) (by decide))

theorem at_entry (hd : 1000000 ≤ d) (hg : entry d p ≤ g) :
    Ready d (slots p) g (g^(step d)) p := by
  have hl : PaneScale.bottom d ≤ g := (Nat.le_add_right _ _).trans hg
  have hs : 2^(PaneScale.width d * slots p) ≤ g := by
    rw [pow_mul]
    exact (Nat.le_add_left _ _).trans hg
  have he : 1 ≤ slots p := by unfold slots; omega
  have hx : slots p ^ 8 ≤ g := by
    apply (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le : slots p ≤ 2^slots p) 8).trans
    rw [← pow_mul,mul_comm (slots p)]
    exact (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (PaneScale.width_large d))).trans hs
  have hn : (2*d+28)*d+16 ≤ g := (Nat.le_add_left _ _).trans hl
  have hk := Nat.le_self_pow (step_pos hd).ne' g
  obtain ⟨_,_,_,_,h₂,_⟩ := PaneScale.find_exponent hd hl
  refine ⟨⟨hd,?_,rfl,⟨by omega,hn,?_⟩⟩,h₂.trans hk,hx.trans hk,le_rfl⟩
  · exact (Nat.le_self_pow (by decide : 8 ≠ 0) _).trans (hx.trans hk)
  exact (Nat.pow_le_pow_right (by decide) (PaneScale.span_le d he)).trans hs

private theorem compare_exponent {q n : ℕ} (hq : 0 < q) (hl : q^n ≤ g)
    (hu : g < q^(e+1)) : n ≤ e := by
  by_contra! h
  exact (not_lt_of_ge ((Nat.pow_le_pow_right hq (show e+1 ≤ n from h)).trans hl)) hu

private theorem portion (he : 53000 ≤ e) :
    1 ≤ e/8 ∧ slots (e/8) ≤ e ∧ e+1 ≤ 16*(e/8+1) := by
  unfold slots capacity
  omega

theorem choose (hd : 1000000 ≤ d) (hg : floorBase d ≤ g)
    (hs : K = g^(step d)) (hr : log ((r₀:ℝ)+1) ≤ factor d * (log (K:ℝ))^2) :
    ∃ e p : ℕ, Ready d e g K p ∧ r₀ ≤ K^p := by
  subst K
  obtain ⟨e,_,hu,hb,hl,he⟩ :=
    PaneScale.find_exponent hd ((Nat.le_add_right _ _).trans hg)
  have hmax : (2^PaneScale.width d)^53000 ≤ g := by
    unfold floorBase at hg
    exact (Nat.le_add_left _ _).trans hg
  have hex := compare_exponent (zero_lt_one.trans (PaneScale.base_two d)) hmax hu
  let p := e/8
  obtain ⟨hp,hs',hex'⟩ := portion hex
  have hk := Nat.le_self_pow (step_pos hd).ne' g
  refine ⟨e,p,⟨hb,hl.trans hk,he.trans hk,hs'⟩,?_⟩
  have ha : 0 < PaneScale.width d * 16 := by
    have := PaneScale.width_large d
    positivity
  have hm : 2 ≤ g := (by decide : 2 ≤ 2^256).trans hl
  have hu' : g < (2^(PaneScale.width d * 16))^(p+1) := by
    rw [pow_mul,← pow_mul _ 16]
    apply hu.trans_le
    exact Nat.pow_le_pow_right (zero_lt_one.trans (PaneScale.base_two d)) hex'
  have hn : 1 ≤ ((g^(step d):ℕ):ℝ) := by
    exact_mod_cast (show 1 ≤ g^(step d) by exact ((by decide : 1 ≤ 2).trans hm).trans hk)
  have hu'' : ((g^(step d):ℕ):ℝ) ≤ 2 * (g:ℝ)^(step d) := by
    rw [Nat.cast_pow]
    linarith only [show 0 ≤ (g:ℝ)^(step d) by positivity]
  exact (PaneScale.logarithm_rank (step_pos hd) ha hp hm hn hu'' hu' hr).trans
    (Nat.pow_le_pow_left hk _)

end LogRank.ReachCut
