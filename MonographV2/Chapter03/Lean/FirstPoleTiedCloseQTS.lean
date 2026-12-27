import FirstPoleTiedTests
import FirstPoleTiedCellsQC02
import FirstPoleTiedCellsQC03

/-! Retain only the necessary residue conditions for the qts charts. Both affine parameters may have a pole. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 9600000

open IsLocalRing
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {z : Fin 11 → K} {R S : K} [CharP (ResidueField V.valuationSubring) 31]

theorem reduce_qtsb (p : Chart V true true R S z)
    (w0 : Axis V z topIdx 2) (w1 : Axis V z midIdx 2) (w2 : Axis V z oddIdx 0) : Corner V z true true := by
  have t0 : V (z 0)<1 := (w1.prior 0 (by decide))
  have y0 : picture V z 0=0 := picture_zero (by decide) (by decide) t0
  have t1 : z 1=1 := w2.atOne
  have y1 : picture V z 1=1 := picture_one (by decide) (by decide) t1
  have t2 : V (z 2)<1 := (w0.prior 0 (by decide))
  have y2 : picture V z 2=0 := picture_zero (by decide) (by decide) t2
  have t3 : V (z 3)<1 := (w1.prior 1 (by decide))
  have y3 : picture V z 3=0 := picture_zero (by decide) (by decide) t3
  have t5 : V (z 5)<1 := (w0.prior 1 (by decide))
  have y5 : picture V z 5=0 := picture_zero (by decide) (by decide) t5
  have t6 : z 6=1 := w0.atOne
  have y6 : picture V z 6=1 := picture_one (by decide) (by decide) t6
  have t9 : z 9=1 := w1.atOne
  have y9 : picture V z 9=1 := picture_one (by decide) (by decide) t9
  have eq := p.initial
  cases hu : hasPole V (z 7) <;> cases hc : hasPole V (z 8)
  · rw [hu,hc] at eq
    exact (reject_qtsb00 (picture V z) y0 y1 y2 y3 y5 y6 y9 eq).elim
  · rw [hu,hc] at eq
    exact (reject_qtsb01 (picture V z) y0 y1 y2 y3 y5 y6 (pole_c hc) y9 eq).elim
  · rw [hu,hc] at eq
    exact (reject_qtsb10 (picture V z) y0 y1 y2 y3 y5 y6 (pole_u hu) y9 eq).elim
  · rw [hu,hc] at eq
    exact (reject_qtsb11 (picture V z) y0 y1 y2 y3 y5 y6 (pole_u hu) (pole_c hc) y9 eq).elim

#print axioms reduce_qtsb

theorem reduce_qtsg (p : Chart V true true R S z)
    (w0 : Axis V z topIdx 2) (w1 : Axis V z midIdx 2) (w2 : Axis V z oddIdx 1) : Corner V z true true := by
  have t0 : V (z 0)<1 := (w1.prior 0 (by decide))
  have y0 : picture V z 0=0 := picture_zero (by decide) (by decide) t0
  have t1 : V (z 1)<1 := (w2.prior 0 (by decide))
  have y1 : picture V z 1=0 := picture_zero (by decide) (by decide) t1
  have t2 : V (z 2)<1 := (w0.prior 0 (by decide))
  have y2 : picture V z 2=0 := picture_zero (by decide) (by decide) t2
  have t3 : V (z 3)<1 := (w1.prior 1 (by decide))
  have y3 : picture V z 3=0 := picture_zero (by decide) (by decide) t3
  have t4 : z 4=1 := w2.atOne
  have y4 : picture V z 4=1 := picture_one (by decide) (by decide) t4
  have t5 : V (z 5)<1 := (w0.prior 1 (by decide))
  have y5 : picture V z 5=0 := picture_zero (by decide) (by decide) t5
  have t6 : z 6=1 := w0.atOne
  have y6 : picture V z 6=1 := picture_one (by decide) (by decide) t6
  have t9 : z 9=1 := w1.atOne
  have y9 : picture V z 9=1 := picture_one (by decide) (by decide) t9
  have eq := p.initial
  cases hu : hasPole V (z 7) <;> cases hc : hasPole V (z 8)
  · rw [hu,hc] at eq
    exact (reject_qtsg00 (picture V z) y0 y1 y2 y3 y4 y5 y6 y9 eq).elim
  · rw [hu,hc] at eq
    exact (reject_qtsg01 (picture V z) y0 y1 y2 y3 y4 y5 y6 (pole_c hc) y9 eq).elim
  · rw [hu,hc] at eq
    exact (reject_qtsg10 (picture V z) y0 y1 y2 y3 y4 y5 y6 (pole_u hu) y9 eq).elim
  · rw [hu,hc] at eq
    exact (reject_qtsg11 (picture V z) y0 y1 y2 y3 y4 y5 y6 (pole_u hu) (pole_c hc) y9 eq).elim

#print axioms reduce_qtsg

theorem reduce_qtsr (p : Chart V true true R S z)
    (w0 : Axis V z topIdx 2) (w1 : Axis V z midIdx 2) (w2 : Axis V z oddIdx 2) : Corner V z true true := by
  have t0 : V (z 0)<1 := (w1.prior 0 (by decide))
  have y0 : picture V z 0=0 := picture_zero (by decide) (by decide) t0
  have t1 : V (z 1)<1 := (w2.prior 0 (by decide))
  have y1 : picture V z 1=0 := picture_zero (by decide) (by decide) t1
  have t2 : V (z 2)<1 := (w0.prior 0 (by decide))
  have y2 : picture V z 2=0 := picture_zero (by decide) (by decide) t2
  have t3 : V (z 3)<1 := (w1.prior 1 (by decide))
  have y3 : picture V z 3=0 := picture_zero (by decide) (by decide) t3
  have t4 : V (z 4)<1 := (w2.prior 1 (by decide))
  have y4 : picture V z 4=0 := picture_zero (by decide) (by decide) t4
  have t5 : V (z 5)<1 := (w0.prior 1 (by decide))
  have y5 : picture V z 5=0 := picture_zero (by decide) (by decide) t5
  have t6 : z 6=1 := w0.atOne
  have y6 : picture V z 6=1 := picture_one (by decide) (by decide) t6
  have t9 : z 9=1 := w1.atOne
  have y9 : picture V z 9=1 := picture_one (by decide) (by decide) t9
  have t10 : z 10=1 := w2.atOne
  have y10 : picture V z 10=1 := picture_one (by decide) (by decide) t10
  have eq := p.initial
  cases hu : hasPole V (z 7) <;> cases hc : hasPole V (z 8)
  · rw [hu,hc] at eq
    exact (reject_qtsr00 (picture V z) y0 y1 y2 y3 y4 y5 y6 y9 y10 eq).elim
  · rw [hu,hc] at eq
    exact (reject_qtsr01 (picture V z) y0 y1 y2 y3 y4 y5 y6 (pole_c hc) y9 y10 eq).elim
  · rw [hu,hc] at eq
    exact (reject_qtsr10 (picture V z) y0 y1 y2 y3 y4 y5 y6 (pole_u hu) y9 y10 eq).elim
  · rw [hu,hc] at eq
    exact (reject_qtsr11 (picture V z) y0 y1 y2 y3 y4 y5 y6 (pole_u hu) (pole_c hc) y9 y10 eq).elim

#print axioms reduce_qtsr
end
end MultiplicationBudget.BReflection.Balanced
