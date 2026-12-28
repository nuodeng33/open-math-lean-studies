module

public import Pools.Main

@[expose] public section
namespace MultiplicationBudget.SharpLimits
open Packing Packing.Scale Pools CutRanks Variations AlgebraicBoundary Finset
noncomputable section

open Filter Topology

def toll (R : ℕ) := 1+4/(R:ℝ)

lemma toll_ge (R : ℕ) : 1 ≤ toll R := by unfold toll; exact le_add_of_nonneg_right (by positivity)

lemma toll_le {R : ℕ} (h : 8 ≤ R) : toll R ≤ 2 := by
  have hr : (8:ℝ) ≤ R := by exact_mod_cast h
  unfold toll
  have : 4/(R:ℝ) ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  linarith

lemma narrow (j : ℕ) : ∃ R : ℕ, 8 ≤ R ∧ (toll R^3)^(2^j) ≤ 2 := by
  have lim : Tendsto (fun R : ℕ => 4/(R:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have small := (((lim.const_add 1).pow 3).pow (2^j))
  simp only [add_zero,one_pow] at small
  obtain ⟨R,large,le⟩ := ((eventually_ge_atTop 8).and
    (small.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)))).exists
  exact ⟨R,large,le.le⟩

structure Control (R S a f u : ℕ) (p w : ℝ) : Prop where
  wide : 8 ≤ R
  pos : 0 < a
  fee : R*(2*f) ≤ a
  nonneg : 0 ≤ p
  initial : (S:ℝ)*p ≤ 1
  weight : w^2*(2*u)*R ≤ a

variable {R S a f u : ℕ} {p w : ℝ}

lemma Control.base (h : Control R S a f u p w) : 0 < R := by have := h.wide; omega

lemma Control.few (h : Control R S a f u p w) : 2*f ≤ a :=
  (Nat.le_mul_of_pos_left _ h.base).trans h.fee

lemma Control.over {m v : ℕ} (h : Control R S a f u p w) (hm : a ≤ m) (hv : v ≤ u) :
    overhead w v m ≤ toll R := by
  have Rpos := h.base
  have mpos := h.pos.trans_le hm
  have le : w^2*(2*v)*R ≤ (m:ℝ) := by
    apply le_trans _ ((h.weight).trans (by exact_mod_cast hm : (a:ℝ) ≤ m))
    gcongr
  unfold overhead toll
  apply add_le_add_right
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [le, Nat.cast_nonneg (α := ℝ) m]

end
end MultiplicationBudget.SharpLimits
