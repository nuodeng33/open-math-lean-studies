module

public import TaperedConstruction.Overhead
public import BudgetAsymptotics.Segment

@[expose] public section

namespace MultiplicationBudget.TaperedConstruction.Geometric
open Polynomial
noncomputable section

open Filter SecondTerm
open BudgetAsymptotics
open scoped Topology

def layers (m : ℕ) := ⌊T m + V m⌋₊ - 20
def bits (m : ℕ) := 2 * ⌈T m⌉₊
def cuts (m : ℕ) := Segment.tail m
def pieces (m : ℕ) := (2:ℕ)^cuts m

lemma pieces_cast (m : ℕ) : (pieces m:ℝ) = Segment.grid m := Segment.q_cast m

lemma power_log {m : ℕ} (hm : 0 < m) (ht : 256 ≤ T m) (hv : 0 ≤ V m) :
    (2:ℝ)^20 * 2^layers m ≤ m * T m ∧
    (m:ℝ) * T m ≤ 2^21 * (2:ℝ)^layers m := by
  have hp : 0 < T m := by linarith
  have hx : 20 ≤ ⌊T m + V m⌋₊ := Nat.le_floor (by push_cast;linarith)
  let n := ⌊T m+V m⌋₊
  have hn : (n:ℝ) ≤ T m+V m := Nat.floor_le (by linarith)
  have hn' : T m+V m ≤ (n:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have eq : Real.logb 2 ((m:ℝ)*T m) = T m+V m :=
    Real.logb_mul (by positivity) hp.ne'
  have h₂ : (1:ℝ) < 2 := by norm_num
  have he : 20+layers m = n := Nat.add_sub_of_le hx
  rw [← pow_add,he,← pow_add,show 21+layers m = n+1 by omega]
  constructor
  · have h := (Real.le_logb_iff_rpow_le h₂ (by positivity : 0 < (m:ℝ)*T m)).mp
      (hn.trans_eq eq.symm)
    rwa [Real.rpow_natCast] at h
  · have h₀ : Real.logb 2 ((m:ℝ)*T m) ≤ ((n+1:ℕ):ℝ) := by rw [eq];push_cast;exact hn'
    have h := (Real.logb_le_iff_le_rpow h₂ (by positivity : 0 < (m:ℝ)*T m)).mp h₀
    rwa [Real.rpow_natCast] at h

lemma bits_bound {m : ℕ} (hm : 0 < m) : m^2 ≤ 2^bits m := by
  have h₀ : Real.logb 2 (m:ℝ) ≤ (⌈T m⌉₊:ℝ) := Nat.le_ceil _
  have h := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2)
    (by positivity : 0 < (m:ℝ))).mp h₀
  rw [Real.rpow_natCast] at h
  rw [bits,mul_comm,pow_mul]
  exact Nat.pow_le_pow_left (by exact_mod_cast h) 2

structure Window (m : ℕ) : Prop where
  positive : 0 < m
  large : 256 ≤ T m
  log_nonneg : 0 ≤ V m
  surplus : (2:ℝ)^30 * T m ^ 8 ≤ m
  lower : T m/2 ≤ (layers m:ℝ)
  upper : (layers m:ℝ)+1 ≤ 2*T m
  floor : T m + V m - 20 ≤ (layers m:ℝ)+1
  depth : 2*cuts m ≤ layers m
  budget_bits : bits m ≤ 4*layers m
  first : (2:ℝ)^20 * 2^layers m ≤ m*T m
  second : (m:ℝ)*T m ≤ 2^21 * (2:ℝ)^layers m
  pieces_lower : T m ^ 4 ≤ 16 * (pieces m:ℝ)
  pieces_upper : (pieces m:ℝ) ≤ 2 * T m ^ 4

theorem window_eventually : ∀ᶠ m : ℕ in atTop, Window m := by
  have hv := (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 one_ne_zero).comp T_atTop
  have hv' : Tendsto (fun m => V m / T m) atTop (𝓝 0) := by
    simpa only [Function.comp_def,pow_one,one_mul,add_zero,V] using hv
  filter_upwards [Segment.grid_window,Segment.budget_window,T_atTop.eventually_ge_atTop 256,
    eventually_gt_atTop 0, hv'.eventually (gt_mem_nhds (show (0:ℝ) < 1/16 by norm_num)),
    (Segment.negligible_power 8).eventually (gt_mem_nhds
      (show (0:ℝ) < 1/2^30 by norm_num))] with m hg hw ht hm hv he
  have hp : 0 < T m := by linarith
  have hl : 0 ≤ V m := Real.logb_nonneg (by norm_num) (by linarith)
  have hl' : V m < (1/16)*T m := (div_lt_iff₀ hp).mp hv
  have hx : 20 ≤ ⌊T m + V m⌋₊ := Nat.le_floor (by push_cast;linarith)
  have hf : (layers m:ℝ) + 20 = (⌊T m + V m⌋₊:ℝ) := by
    rw [layers,Nat.cast_sub hx];push_cast;ring
  have h₁ := Nat.floor_le (show 0 ≤ T m+V m by positivity)
  have h₂ := Nat.lt_floor_add_one (T m+V m)
  have h₃ := (div_lt_iff₀ (show 0 < (m:ℝ) by positivity)).mp he
  obtain ⟨_,ha,_,hb,_⟩ := hw
  have hlog : Real.logb 2 (Segment.level m) ≤ V m :=
    Real.logb_le_logb_of_le (by norm_num) (one_pos.trans_le ha) hb
  have hx' : (cuts m:ℝ) < 4*V m+1 := by
    rw [cuts,Segment.tail,Real.logb_pow]
    push_cast
    have hus := Real.logb_nonneg (by norm_num : (1:ℝ)<2) ha
    exact (Nat.ceil_lt_add_one (by positivity)).trans_le (by linarith)
  have h₄ : (bits m:ℝ) ≤ 4*(layers m:ℝ) := by
    rw [bits]; push_cast; linarith [Nat.ceil_lt_add_one hp.le]
  have h₅ : 2*(cuts m:ℝ) ≤ (layers m:ℝ) := by linarith
  obtain ⟨hlb,hub⟩ := power_log hm ht hl
  refine ⟨hm,ht,hl,by linarith only [h₃],by linarith,by linarith,by linarith,
    by exact_mod_cast h₅,by exact_mod_cast h₄,hlb,hub,?_,?_⟩
  · rw [pieces_cast]; exact hg.2.1
  · rw [pieces_cast]
    exact (Segment.grid_bounds ha).2.le.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (one_pos.trans_le ha).le hb _) (by norm_num))

end
end MultiplicationBudget.TaperedConstruction.Geometric
