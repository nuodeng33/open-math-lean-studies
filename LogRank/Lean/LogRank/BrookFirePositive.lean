module

public import LogRank.BrookFireBlock
public import LogRank.BrookFireFilters

/-! Pay for one positive branch after splitting the two distinguished indices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
namespace Fire

variable {I : Type} [Fintype I] {d h n : ℕ}

variable {A : BranchMap I h} {Y : FieldOf I} {H : I → FieldOf I}
    {a b g τ : I → ℝ} {s L : ℝ}

private theorem abs_three {x y z r : ℝ} (hx : |x| ≤ r) (hy : |y| ≤ r)
    (hz : |z| ≤ r) : |x+y+z| ≤ 3*r := by
  refine (abs_add_le _ _).trans ?_
  linarith only [abs_add_le x y,hx,hy,hz]

theorem positive_branch (hd : 0 < d) (hL : 0 < L) (hs : 1 ≤ s)
    (hA : Cost A (64^h)) (ha : ∀ i, |a i| ≤ 1)
    (hb : ∀ i, 0 ≤ b i) (hu : ∀ i, b i ≤ 2) (hg : ∀ i, 0 ≤ g i)
    (hτ : ∀ i, (τ i)^2 ≤ rate d L)
    (ht : Cost (Exchange.turn
      (screened A (below (s^2) g a) (heavy d b (fun i => √(b i)))))
      (64^h*2*((d:ℝ)⁻¹)^2))
    (hp : 1 ≤ h) (hh : h ≤ d) (hy : Within d Y) (hH : ∀ i, Within (d-1) (H i)) :
    |bracket d Y (contractWord (branch A τ a (fun i => √(b i))) H)| ≤
      3*(fee L s h * √(sqMean d Y + load d g Y) * √(vsq d H)) := by
  rw [split_branch A d (s^2) g b,contractWord_add,contractWord_add,
    bracket_add_right,bracket_add_right]
  refine abs_three ?_ ?_ ?_
  · have hc (i : I) : (√(b i))^2 ≤ 2 := by rw [Real.sq_sqrt (hb i)]; exact hu i
    exact direct_term hd hL hs hA (above_bound (s^2) g ha) hc (by norm_num) hτ
      (above_support (s^2) g a) hh hy hH (above_reward hg hs d Y)
  · exact direct_term hd hL hs hA (below_bound (s^2) g ha) (light_bound hd hb)
      (by positivity) hτ (fun i hi => (hi (mem_univ i)).elim)
      hh hy hH (light_reward hd hg hs hy)
  exact reversed_term hd hL hs hA (below_bound (s^2) g ha)
    (heavy_bound d hb hu) hτ ht hp hh hy hH (base_reward hg hs d Y)

end Fire
end LogRank.Square.Fast.Brook
