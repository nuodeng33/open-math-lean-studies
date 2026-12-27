import FirstPoleTiedTests
import FirstPoleTiedCellsMR00
import FirstPoleTiedCellsMR01
import FirstPoleTiedCellsMC00
import FirstPoleTiedCellsMR02

/-! Retain only the necessary residue conditions for the m charts. Both affine parameters may have a pole. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 9600000

open IsLocalRing
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {z : Fin 11 → K} {R S : K} [CharP (ResidueField V.valuationSubring) 31]

theorem reduce_mb (p : Chart V false false R S z) (h0 : V (z 0)<1)
    (w0 : Axis V z oddIdx 0) : Corner V z false false := by
  have t0 : V (z 0)<1 := h0
  have y0 : picture V z 0=0 := picture_zero (by decide) (by decide) t0
  have t1 : z 1=1 := w0.atOne
  have y1 : picture V z 1=1 := picture_one (by decide) (by decide) t1
  have eq := p.initial
  cases hu : hasPole V (z 7) <;> cases hc : hasPole V (z 8)
  · exact .mb t0 t1 (pole_false hu)
  · exact .mb t0 t1 (pole_false hu)
  · rw [hu,hc] at eq
    exact (reject_mb10 (picture V z) y0 y1 (pole_u hu) eq).elim
  · rw [hu,hc] at eq
    exact (reject_mb11 (picture V z) y0 y1 (pole_u hu) (pole_c hc) eq).elim

#print axioms reduce_mb

theorem reduce_mg (p : Chart V false false R S z) (h0 : V (z 0)<1)
    (w0 : Axis V z oddIdx 1) : Corner V z false false := by
  have t0 : V (z 0)<1 := h0
  have y0 : picture V z 0=0 := picture_zero (by decide) (by decide) t0
  have t1 : V (z 1)<1 := (w0.prior 0 (by decide))
  have y1 : picture V z 1=0 := picture_zero (by decide) (by decide) t1
  have t4 : z 4=1 := w0.atOne
  have y4 : picture V z 4=1 := picture_one (by decide) (by decide) t4
  have eq := p.initial
  cases hu : hasPole V (z 7) <;> cases hc : hasPole V (z 8)
  · rw [hu,hc] at eq
    exact (reject_mg00 (picture V z) y0 y1 y4 eq).elim
  · rw [hu,hc] at eq
    exact (reject_mg01 (picture V z) y0 y1 y4 (pole_c hc) eq).elim
  · rw [hu,hc] at eq
    exact (reject_mg10 (picture V z) y0 y1 y4 (pole_u hu) eq).elim
  · rw [hu,hc] at eq
    exact (reject_mg11 (picture V z) y0 y1 y4 (pole_u hu) (pole_c hc) eq).elim

#print axioms reduce_mg

theorem reduce_mr (p : Chart V false false R S z) (h0 : V (z 0)<1)
    (w0 : Axis V z oddIdx 2) : Corner V z false false := by
  have t0 : V (z 0)<1 := h0
  have y0 : picture V z 0=0 := picture_zero (by decide) (by decide) t0
  have t1 : V (z 1)<1 := (w0.prior 0 (by decide))
  have y1 : picture V z 1=0 := picture_zero (by decide) (by decide) t1
  have t4 : V (z 4)<1 := (w0.prior 1 (by decide))
  have y4 : picture V z 4=0 := picture_zero (by decide) (by decide) t4
  have t10 : z 10=1 := w0.atOne
  have y10 : picture V z 10=1 := picture_one (by decide) (by decide) t10
  have eq := p.initial
  cases hu : hasPole V (z 7) <;> cases hc : hasPole V (z 8)
  · rw [hu,hc] at eq
    exact (reject_mr00 (picture V z) y0 y1 y4 y10 eq).elim
  · rw [hu,hc] at eq
    exact (reject_mr01 (picture V z) y0 y1 y4 (pole_c hc) y10 eq).elim
  · rw [hu,hc] at eq
    exact (reject_mr10 (picture V z) y0 y1 y4 (pole_u hu) y10 eq).elim
  · rw [hu,hc] at eq
    exact (reject_mr11 (picture V z) y0 y1 y4 (pole_u hu) (pole_c hc) y10 eq).elim

#print axioms reduce_mr
end
end MultiplicationBudget.BReflection.Balanced
