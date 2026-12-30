module

public import LogRank.BasinStep

/-! Each additional threshold multiplies the available degree exponent by sixteen. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
namespace Fire

variable {I : Type} [Fintype I] {h : ℕ}
variable {A : BranchMap I h} {τ a b g : I → ℝ} {d : ℕ} {L S s : ℝ}
    {Y : FieldOf I} {H : I → FieldOf I}

theorem WindowBounds.iterate (w : WindowBounds A τ a b g d L)
    (hS : 2 ≤ S) (hs : 1 ≤ s) (p : ℕ) (hm : (d:ℝ) ≤ (s^2)^(16^(p+1)))
    (hy : Within d Y) (hh : ∀ i, Within (d-1) (H i)) :
    |lowPair A τ a b g d Y H s| ≤
      (2*(p:ℝ)+2) * costUnit h d L S g Y H := by
  induction p generalizing s with
  | zero =>
    rw [Nat.cast_zero,mul_zero,zero_add]
    exact w.finish (by linarith only [hS]) hs hm hy hh
  | succ p ih =>
    have he : (s^16)^2 = (s^2)^16 := by rw [← pow_mul,Nat.mul_comm 16 2,pow_mul]
    have ht : (d:ℝ) ≤ ((s^16)^2)^(16^(p+1)) := by
      rw [he,← pow_mul,← pow_succ']
      exact hm
    refine (w.step hS hs hy hh).trans ?_
    refine (add_le_add le_rfl (ih (one_le_pow₀ hs) ht)).trans_eq ?_
    rw [Nat.cast_succ]
    ring

theorem WindowBounds.all (w : WindowBounds A τ a b g d L)
    (hS : 2 ≤ S) (p : ℕ) (hm : (d:ℝ) ≤ (S^2)^(16^(p+1)))
    (hy : Within d Y) (hh : ∀ i, Within (d-1) (H i)) :
    |bracket d Y (contractWord (branch A τ a (fun i => √(b i))) H)| ≤
      (2*(p:ℝ)+3) * costUnit h d L S g Y H := by
  have hs : 1 ≤ S := by linarith only [hS]
  have he (c : I → ℝ) : branch A τ a c =
      branch A τ (above (S^2) g a) c + branch A τ (below (S^2) g a) c := by
    ext o z
    rcases z with ⟨i,x⟩
    simp only [Matrix.add_apply,branch_apply,above,below]
    split <;> simp
  have hc (i : I) : (√(b i))^2 ≤ 2 := by rw [Real.sq_sqrt (w.base i)]; exact w.upper i
  rw [he,contractWord_add,bracket_add_right]
  have hu := direct_term w.degree w.scale hs w.cost (above_bound (S^2) g w.output)
    hc (by norm_num) w.tape (above_support (S^2) g a)
    w.fits hy hh (above_reward w.weight hs d Y)
  refine (abs_add_le _ _).trans ((add_le_add hu (w.iterate hS hs p hm hy hh)).trans_eq ?_)
  unfold costUnit
  ring

end Fire
end LogRank.Square.Fast.Brook
