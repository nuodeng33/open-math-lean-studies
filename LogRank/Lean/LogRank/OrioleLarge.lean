module

public import LogRank.OrioleDiscrete
public import LogRank.OrioleShape

/-! Let both precision levels grow with rank. All witnesses are integral and the protocol is for the original table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Oriole

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
variable {X Y Z V I : Type} {a b d e j k l m n p q r s t u v z₀ B C G K : ℕ}
    {f : X → Y → Bool} {c : ℝ}
open RillRun (grades slot charge updated grade_scaled grade_shift grade_enough slot_large grades_large)


open Refine.All
variable [Fintype X] [Fintype Y]

theorem integral (h : 2^60 ≤ log (2+log ((r:ℝ)+1)))
    (hf : (commMatrix f).rank ≤ r) :
    let J := 2 + log ((r:ℝ)+1)
    (detCommComplexity f:ℝ)+1 ≤ exp (√8 * √(J*log J) + (2^32+108)*√J) := by
  intro J
  obtain ⟨z₀,n,p,hz,hn,hp,hm,hl,hu,hc⟩ := scales_of_log h
  have hn' : 8 ≤ n := hz.trans ((Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _).trans_eq hn.symm)
  have ha : 4 ≤ capacity n := by
    have : 1 ≤ (n-2)^2 := Nat.one_le_pow _ _ (by omega)
    unfold capacity
    omega
  have hb : 1 ≤ output n := by unfold output; omega
  have hj : 2 ≤ J := le_add_of_nonneg_right (log_nonneg (by simp))
  have hj' : 12000000 ≤ J := by
    change 2^60 ≤ log J at h
    have hh := log_le_sub_one_of_pos (show 0 < J by linarith only [hj])
    linarith only [h,hh]
  obtain ⟨k,s,B,hk,hpar,hr,hcost⟩ := Rollover.params ha hb hp hc hj'
  have hs : 2^(2^40*n^2) ≤ s := hl.trans (hk.trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 5000)).trans hpar.scale))
  have hd : (detCommComplexity f:ℝ) ≤ (B:ℝ)^(output n) := by
    exact_mod_cast discrete hz hn (hm.trans hk) hs hpar hr hf
  exact ((add_le_add_left hd 1).trans hcost).trans (exp_le_exp.mpr (large_scale hn' hj hu))

end LogRank.Oriole
