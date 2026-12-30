module

public import LogRank.BrookEmitScale

/-! Creation estimates with a common squared norm factor for both orientations. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V] {d k n m : ℕ}
    {T : Matrix I (V × J) ℝ} {δ : ℝ}

variable {h : ℕ} {C : ℝ} {U : Matrix I (V × I) ℝ}
    {Tₕ : Matrix I (V × Tape I h) ℝ} {q : FieldOf I}

theorem remove_scaling {X : V → FieldOf I} {B : ℝ} (hc : 0 < C)
    (hx : (∑ v, sqMean d ((((√C)⁻¹:ℝ):ℂ) • X v)) ≤ B) :
    (∑ v, sqMean d (X v)) ≤ C*B := by
  have h (v : V) : (((√C)⁻¹:ℝ):ℂ) • X v = ((√C)⁻¹:ℝ) • X v := by
    funext g
    exact Complex.real_smul.symm
  simp only [h,sqMean_normalized d hc,← Finset.mul_sum] at hx
  exact (inv_mul_le_iff₀ hc).mp hx

theorem emitOne_scaled (hc : 0 < C) (ht : Cost U C)
    (hr : Cost (Exchange.turn U) (C*δ^2))
    (hδ : 0 ≤ δ) (hd : δ*d ≤ 1) (hq : Within d q) :
    (∑ v, sqMean d (emitOne U q v)) ≤ C*(3*(d:ℝ)*sqMean d q) := by
  obtain ⟨ha,hb⟩ := normalize_tensor hc ht hr
  apply remove_scaling hc
  simpa only [emitOne_scale] using emitOne_le ha hb hδ hd hq

theorem emitWord_scaled (hc : 0 < C) (ht : Cost Tₕ C)
    (hr : Cost (Exchange.turn Tₕ) (C*δ^2))
    (hδ : 0 ≤ δ) (hd : δ*d ≤ 1) (hh : 1 ≤ h) (hh' : h ≤ d) (hq : Within d q) :
    (∑ v, sqMean (d+h) (emitWord Tₕ q v)) ≤ C*(8^h*(d:ℝ)^h*sqMean d q) := by
  obtain ⟨ha,hb⟩ := normalize_tensor hc ht hr
  apply remove_scaling hc
  simpa only [emitWord_scale] using emitWord_le ha hb hδ hd hh hh' hq

end LogRank.Square.Fast.Brook
