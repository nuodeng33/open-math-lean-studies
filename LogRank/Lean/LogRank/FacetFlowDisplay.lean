module

public import LogRank.FacetFlowToll
public import LogRank.FacetFlowBudget
public import LogRank.GraftMany

/-! A pair of flat frame families gives a removable contraction chosen before the final restriction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FacetFlow

open Finset Real
open scoped Classical
open Matrix Moment Compression
variable {I J H L Z Y : Type} [Fintype I] [Fintype J] [Fintype H] [Fintype L] [Fintype Z]
    {U V T : Finset Y} {k s a m : ℝ}


variable {K e : ℕ} {x : Y → H → ℝ} {y : Y → L → ℝ}
    {z : Y → Z → ℝ} {Q F : Matrix Z (H × L) ℝ}

open PaneFlow Graft

def display (K : ℕ) (s : ℝ) (F : Matrix Z (H × L) ℝ) : Prop :=
  ∃ (m : ℕ) (a : ℝ) (A : Type) (_ : Fintype A) (_ : Nonempty A)
    (S : A → Matrix H (Fin m) ℝ) (R : A → Matrix L (Fin m) ℝ),
    0 < m ∧ m ≤ K^3000 ∧ s ≤ 16 * a ∧ Flat (K:ℝ) S ∧ Flat (K:ℝ) R ∧
    Graft.Thin S ∧ a^2 / (K:ℝ)^9 ≤ Score F S R

theorem display.remove [Nonempty H] [Nonempty L]
    (hK : 10^10 ≤ K) (hr : Ready K e U x y z Q s)
    (hv : V ⊆ U) (hn : V.Nonempty)
    (hl : log ((U.card:ℝ) / V.card) ≤ (K:ℝ)^50000) (h : display K s F) :
    removable (fun i => tens (x i) (y i)) V F (toll H L K s)
      (1/(K:ℝ)^3000) ((K:ℝ)^46000) := by
  have hk : 100 ≤ (K:ℝ) := by exact_mod_cast (show 100 ≤ K by omega)
  have hk' : 2 ≤ (K:ℝ) := by linarith
  have hk0 : 0 < (K:ℝ) := by linarith
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hr.lo
  obtain ⟨m,a,A,instA,neA,S,R,hm,hm',ha,hs,ht,ho,he⟩ := h
  obtain ⟨W,hw,hw',hcard,hwc⟩ := arm_many hr.xtail hv hn hl hr.xunit hK hm hm' hs ho
  refine ⟨W,hw,hw',?_,A × A,inferInstance,bell K S R,1/(m:ℝ),?_,
    bell_short hm hk' hs ht,?_,?_⟩
  · have hd : (V.card:ℝ) / W.card ≤ 2 :=
      (div_le_iff₀ (card_real hw')).mpr (by exact_mod_cast hcard)
    have hu := Real.log_le_sub_one_of_pos (div_pos (card_real hn) (card_real hw'))
    exact (show log ((V.card:ℝ)/W.card) ≤ 1 by linarith).trans
      (one_le_pow₀ (by linarith : 1 ≤ (K:ℝ)))
  · exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hm')
  · exact (toll_gain hk hs0 ha (by positivity)).trans (bell_gain hm hk' he)
  · intro i hi
    rw [div_pow,one_pow,← mul_div_assoc,mul_one]
    exact bell_read hm hk' ht (hwc i hi) (hr.yunit i (hv (hw hi)))

end LogRank.FacetFlow
