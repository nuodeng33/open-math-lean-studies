module

public import StructureCompetition.BinaryForms.Aggregate

/-! Exact two-sided finite top-amplitude restriction for balanced forms with simple real critical directions. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d m r : ℕ} {P : ℝ[X]} {S : Finset ℝ} {b a : ℝ}

theorem aggregate_lower (hd : 0<d) (hm : 0<m) (ha : 0≤a)
    (he : (2*m/π:ℝ)^m≤(d*a)^m * productCap d r^r) :
    2*m/(π*d)*productCap d r^(-((r:ℝ)/m))≤a := by
  have hp := cap_pos hd r
  rw [Real.rpow_neg hp.le,mul_inv_le_iff₀ (Real.rpow_pos_of_pos hp _),
    ←div_div,div_le_iff₀ (by positivity : 0<(d:ℝ))]
  apply le_of_pow_le_pow_left₀ hm.ne' (by positivity)
  rw [mul_right_comm,mul_comm a,mul_pow,←Real.rpow_mul_natCast hp.le,
    div_mul_cancel₀ _ (by positivity),Real.rpow_natCast]
  exact he

theorem CriticalFrame.lower (h : CriticalFrame d P b S) (hd : 0<d)
    (hk : 2≤(fullArcs d P b S).card) :
    let m := (fullArcs d P b S).card
    let r := d-m
    2*m/(π*d)*productCap d r^(-((r:ℝ)/m))≤topAmplitude d P :=
  aggregate_lower hd (by omega) (top_nonneg _ _) (h.aggregate hd hk)

theorem CriticalFrame.finite_restriction (h : CriticalFrame d P b S) (hd : 3≤d)
    (hb : Balanced d P) (hn : ¬Harmonic d P)
    (hk : 2≤(fullArcs d P b S).card) :
    let m := (fullArcs d P b S).card
    let r := d-m
    2*m/(π*d)*productCap d r^(-((r:ℝ)/m))≤topAmplitude d P ∧
    topAmplitude d P≤1/((d:ℝ)-3+2/d) :=
  ⟨h.lower (by omega) hk,hb.top_bound hd hn⟩

end
end StructureCompetition.BinaryForms
