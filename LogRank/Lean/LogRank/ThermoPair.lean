module

public import LogRank.ThermoWord
public import LogRank.BrookFireAdjoint

/-! Return from the adjoint to the original field with reciprocal marker weights. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Thermo

open Real Finset Square Square.Fast Square.Fast.Brook
open scoped Classical
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V]
    {d h m : ℕ} {C : ℝ} {q : FieldOf I}
    {T : Matrix I (V × Tape I h) ℝ} {ρ g : I → ℝ} {κ : V → ℝ}

variable {H : V → FieldOf I} {k : ℕ}

theorem pair (T : Matrix I (V × Tape I h) ℝ) (hq : Within d q)
    (hw : ∀ v, Within k (H v)) (hd : k-h+1 ≤ d) :
    bracket d q (contractWord T H) =
      ∑ v, bracket (d+h) (emitWord T q v) (H v) := by
  have ht := (within_contractWord T hw).mono hd
  rw [fire_bracket_shift hq ht le_rfl (Nat.le_add_right d h)]
  rw [contractWord_pair T hq hw (by omega) (by omega)]
  refine sum_congr rfl fun v _ => ?_
  exact (raiseMany_adjoint (fun x => within_stream T hq x v) (hw v)
    (by omega) (by omega)).symm

theorem bound (hk : ∀ v, 0 < κ v) (hq : Within d q)
    (hw : ∀ v, Within k (H v)) (hd : k-h+1 ≤ d) (hk' : k ≤ d)
    {c E : ℝ} (hc : 0 ≤ c) (he : price d κ T q ≤ c^2*E) :
    |bracket d q (contractWord T H)| ≤
      c*√E*√(∑ v, (κ v)⁻¹ * sqMean d (H v)) := by
  let X (v : V) := (√(κ v) : ℂ) • emitWord T q v
  let Y (v : V) := ((√(κ v))⁻¹ : ℝ) • H v
  have hx : vsq (d+h) X = price d κ T q := by
    refine sum_congr rfl fun v _ => ?_
    dsimp only [X]
    rw [← bracket_self,bracket_smul_left,bracket_smul_right,← mul_assoc,
      ← sq,Real.sq_sqrt (hk v).le,bracket_self]
  have hy : vsq (d+h) Y = ∑ v, (κ v)⁻¹ * sqMean d (H v) := by
    refine sum_congr rfl fun v _ => ?_
    dsimp only [Y]
    rw [sqMean_normalized _ (hk v),sqMean_shift (hw v) (by omega) hk']
  have hf : bracket d q (contractWord T H) = ∑ v, bracket (d+h) (X v) (Y v) := by
    rw [pair T hq hw hd]
    refine sum_congr rfl fun v _ => ?_
    have hz : Y v = (((√(κ v))⁻¹ : ℝ) : ℂ) • H v := by
      funext x
      exact Complex.real_smul
    dsimp only [X]
    rw [hz,bracket_smul_left,bracket_smul_right,
      mul_inv_cancel_left₀ (Real.sqrt_pos.mpr (hk v)).ne']
  rw [hf,← hy]
  exact fire_pair_bound hc (hx.le.trans he)

end LogRank.Thermo
