module

public import LogRank.OrioleShift
public import LogRank.RowCodesReduced
public import LogRank.Messages

/-! Ordinary real rank gives a uniform additive error at the square-root-eight coefficient for actual deterministic binary protocols. -/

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


universe u₁ v₁

private theorem relabel_bound {X : Type u₁} {Y : Type v₁} [Fintype X] [Fintype Y]
    {r : ℕ} {b : ℝ}
    (h : ∀ (A B : Type) [Fintype A] [Fintype B] (g : A → B → Bool),
      (commMatrix g).rank ≤ r → (detCommComplexity g:ℝ)+1 ≤ b)
    (f : X → Y → Bool) (hf : (commMatrix f).rank ≤ r) :
    (detCommComplexity f:ℝ)+1 ≤ b := by
  let e := Fintype.equivFin X
  let g := Fintype.equivFin Y
  let F := fun i j => f (e.symm i) (g.symm j)
  have hr : (commMatrix F).rank = (commMatrix f).rank :=
    (commMatrix f).rank_submatrix e.symm g.symm
  obtain ⟨P,he,hd⟩ := computes_min F
  obtain ⟨Q,hq,hQ⟩ := pull_protocol P e g
  have hmin : detCommComplexity f ≤ detCommComplexity F := by
    apply Nat.sInf_le
    refine ⟨Q,?_,hq.trans_le hd⟩
    funext x y
    simp only [hQ,he,F,Equiv.symm_apply_apply]
  exact (add_le_add_left (Nat.cast_le.mpr hmin) 1).trans (h _ _ F (hr.trans_le hf))

theorem uniform_all {X : Type u₁} {Y : Type v₁} [Fintype X] [Fintype Y]
    {f : X → Y → Bool} (hf : (commMatrix f).rank ≤ r) :
    let J := 2 + log ((r:ℝ)+1)
    (detCommComplexity f:ℝ)+1 ≤ exp (√8 * √(J*log J) + 2^38*√J) :=
  relabel_bound (fun _ _ _ _ _ hf => uniform hf) f hf

theorem standard_all {X : Type u₁} {Y : Type v₁} [Fintype X] [Fintype Y]
    {f : X → Y → Bool} (hr : 3 ≤ r) (hf : (commMatrix f).rank ≤ r) :
    log ((detCommComplexity f:ℝ)+1) ≤
      √8 * √(log (r:ℝ)*log (log (r:ℝ))) + 2^40*√(log (r:ℝ)) := by
  have h₂ : 2 ≤ (r:ℝ) := by exact_mod_cast (by omega : 2 ≤ r)
  apply (log_le_iff_le_exp (by positivity)).mpr
  apply (uniform_all hf).trans
  apply exp_le_exp.mpr
  simpa only [show (4:ℝ)*2^38 = 2^40 by norm_num] using shift h₂ (by norm_num : (16:ℝ) ≤ 2^38)

theorem large_all {X : Type u₁} {Y : Type v₁} [Fintype X] [Fintype Y]
    {f : X → Y → Bool} (hr : 3 ≤ r) (h : 2^60 ≤ log (2+log ((r:ℝ)+1)))
    (hf : (commMatrix f).rank ≤ r) :
    log ((detCommComplexity f:ℝ)+1) ≤
      √8 * √(log (r:ℝ)*log (log (r:ℝ))) + (2^34+432)*√(log (r:ℝ)) := by
  have h₂ : 2 ≤ (r:ℝ) := by exact_mod_cast (by omega : 2 ≤ r)
  apply (log_le_iff_le_exp (by positivity)).mpr
  apply (relabel_bound (fun _ _ _ _ _ hf => integral h hf) f hf).trans
  apply exp_le_exp.mpr
  simpa only [show (4:ℝ)*(2^32+108) = 2^34+432 by norm_num] using
    shift h₂ (by norm_num : (16:ℝ) ≤ 2^32+108)

end LogRank.Oriole
