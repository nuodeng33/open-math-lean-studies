module

public import LogRank.BasinData

/-! Each intermediate threshold incurs the same cost as the entire terminal block. -/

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

theorem WindowBounds.step (w : WindowBounds A τ a b g d L)
    (hS : 2 ≤ S) (hs : 1 ≤ s) (hy : Within d Y) (hh : ∀ i, Within (d-1) (H i)) :
    |lowPair A τ a b g d Y H s| ≤
      2 * costUnit h d L S g Y H + |lowPair A τ a b g d Y H (s^16)| := by
  obtain ⟨k,hk,hkp,hks⟩ := sector_size hs
  obtain ⟨hl,hr⟩ := window_reward hk w.weight hs hS hks d Y
  have he : 1 ≤ S := by linarith only [hS]
  have ha (i : I) : |window s g a i| ≤ 1 :=
    above_bound _ _ (below_bound _ _ w.output) i
  have hz (i : I) (hi : i ∉ active ((s^16)^2) g) : window s g a i = 0 :=
    above_support _ _ _ i hi
  have hu := window_turn (w.turn hs hk hkp) (by positivity)
  rw [lowPair,window_split A k hs g b,contractWord_add,contractWord_add,
    bracket_add_right,bracket_add_right]
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [two_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact direct_term w.degree w.scale he w.cost ha (light_bound hk w.base)
      (by positivity) w.tape hz w.fits hy hh hl
  exact window_term w.degree hk w.scale he w.cost ha
    (heavy_bound k w.base w.upper) w.tape hu hz w.length w.fits hy hh hr

theorem WindowBounds.finish (w : WindowBounds A τ a b g d L)
    (hS : 1 ≤ S) (hs : 1 ≤ s) (hm : (d:ℝ) ≤ (s^2)^16)
    (hy : Within d Y) (hh : ∀ i, Within (d-1) (H i)) :
    |lowPair A τ a b g d Y H s| ≤ 2 * costUnit h d L S g Y H := by
  have he : ∀ i, |below (s^2) g a i| ≤ 1 := below_bound _ _ w.output
  have hzero : above (s^2) g (below (s^2) g a) = 0 := by
    funext i
    simp only [above,below,Pi.zero_apply]
    split <;> rfl
  have hsame : below (s^2) g (below (s^2) g a) = below (s^2) g a := by
    funext i
    simp only [below]
    split <;> rfl
  have hz (τ c : I → ℝ) : branch A τ 0 c = 0 := by
    ext o p
    rcases p with ⟨i,x⟩
    rw [branch_apply,Pi.zero_apply,zero_mul,zero_mul,zero_mul,Matrix.zero_apply]
  rw [lowPair,split_branch A d (s^2) g b,hzero,hz,zero_add,hsame,
    contractWord_add,bracket_add_right,two_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact direct_term w.degree w.scale hS w.cost he (light_bound w.degree w.base)
      (by positivity) w.tape (fun i hi => (hi (mem_univ i)).elim)
      w.fits hy hh (light_reward w.degree w.weight hS hy)
  exact reversed_term w.degree w.scale hS w.cost he
    (heavy_bound d w.base w.upper) w.tape (w.turn hs w.degree hm)
    w.length w.fits hy hh (base_reward w.weight hS d Y)

end Fire
end LogRank.Square.Fast.Brook
