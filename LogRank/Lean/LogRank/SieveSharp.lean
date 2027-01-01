module

public import LogRank.SieveLedger

/-! The numerical infimum survives replacement of the fourth-power charge by actual universal one-label tests. The gain cap and dilation rule are still assumptions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Sieve

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression
variable {d t a e r : ℕ}
variable {H L I J Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype J] [Fintype Z]
  {A : Y → Matrix H I ℝ} {F : Y → Matrix H J ℝ}
  {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ}
  {U V T : Finset Y}



variable {s p W j G : ℕ}

theorem test_budget (h : RillRun.Budget p W j G) (hs : 2 ≤ s) :
    Tested s p W j G := by
  have ht : 1 < (s:ℝ) := by exact_mod_cast hs
  have h0 := zero_lt_one.trans ht
  induction h with
  | empty => exact .empty
  | @step i g a x gain bill _ ih =>
    refine .step (R := (s:ℝ)^(64*a*p)) gain (one_le_pow₀ ht.le) ?_ ?_ ih
    · apply fourth_suffices _ (by positivity) (by positivity)
      rw [inv_pow,← pow_mul,show 16*a*p*4 = 64*a*p by ring,
        mul_inv_cancel₀ (by positivity)]
    rw [← pow_add]
    exact pow_le_pow_right₀ ht.le bill

def ratios (s : ℕ) : Set ℝ :=
  {x | ∃ A W p j G : ℕ, 0 < p ∧ 0 < A ∧ Tested s p W j G ∧ A*p ≤ 2*G ∧
    x = (W:ℝ) / √(2*(A:ℝ))}

theorem ratios_eq (hs : 2 ≤ s) : ratios s = RillRun.Budget.costs := by
  ext x
  constructor
  · rintro ⟨A,W,p,j,G,hp,ha,h,hi,hx⟩
    exact ⟨A,W,p,j,G,hp,ha,h.budget hs hp,hi,hx⟩
  rintro ⟨A,W,p,j,G,hp,ha,h,hi,hx⟩
  exact ⟨A,W,p,j,G,hp,ha,test_budget h hs,hi,hx⟩

theorem sharp (hs : 2 ≤ s) : IsGLB (ratios s) (√8) :=
  (ratios_eq hs).symm ▸ RillRun.Budget.sharp

theorem strict (hs : 2 ≤ s) {x : ℝ} (hx : x ∈ ratios s) : √8 < x :=
  RillRun.Budget.above (by rwa [← ratios_eq hs])

end LogRank.Sieve
