module

public import LogRank.ThermoOrder

/-! Sum the positive-degree inverse-chain terms with the same marker budget. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Thermo

open Real Finset Square Square.Fast Square.Fast.Brook
open scoped Classical
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V]
    {d h m : ℕ} {C : ℝ} {q : FieldOf I}
variable {M : Matrix I (I × I) ℝ} {w ρ κ g σ b : I → ℝ}
    {r ε a : ℝ} {Q : FieldOf I} {H : I → FieldOf I}

theorem Run.word_pair (x : Run M w ρ κ g d m r ε) (hs : Valid σ)
    (hh : 1 ≤ h) (hd : h ≤ d) (hq : Within d Q)
    (hw : ∀ i, Within (d-1) (H i)) :
    |bracket d Q (contractWord (term M w σ r h) H)| ≤
      fee d m r h * √(sqMean d Q + Brook.load d g Q) *
        √(∑ i, (κ i)⁻¹ * sqMean d (H i)) := by
  have := x.ratio_pos
  refine bound x.pos hq hw (by omega) (Nat.sub_le _ _) ?_ (x.word hs hh hd hq)
  unfold fee
  positivity

theorem Run.positive (x : Run M w ρ κ g d m r ε) (hs : Valid σ)
    (hq : Within d Q) (hw : ∀ i, Within (d-1) (H i)) :
    |bracket d Q (fire M d w (nozzle r σ) σ H -
      raiseOne (fun i => (σ i:ℂ) • H i))| ≤
      ε/16 * √(sqMean d Q + Brook.load d g Q) * √(∑ i, (κ i)⁻¹ * sqMean d (H i)) := by
  rw [fire_eq,add_sub_cancel_left,bracket_sum_right]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hz := sum_le_sum (s := range d) fun n hn =>
    x.word_pair hs (h := n+1) (by omega) (mem_range.mp hn) hq hw
  refine hz.trans ?_
  rw [← Finset.sum_mul,← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (x.sum_fee _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

end LogRank.Thermo
