import FirstPoleTiedTests
import FirstPoleTiedCellsQR02
import FirstPoleTiedCellsQC00
import FirstPoleTiedCellsQC01

/-! Retain only the necessary residue conditions for the qds charts. Both affine parameters may have a pole. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 9600000

open IsLocalRing
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {z : Fin 11 → K} {R S : K} [CharP (ResidueField V.valuationSubring) 31]

theorem reduce_qdsb (p : Chart V true true R S z)
    (w0 : Axis V z topIdx 0) (w1 : Axis V z midIdx 2) (w2 : Axis V z oddIdx 0) : Corner V z true true := by
  have t0 : V (z 0)<1 := (w1.prior 0 (by decide))
  have y0 : picture V z 0=0 := picture_zero (by decide) (by decide) t0
  have t1 : z 1=1 := w2.atOne
  have y1 : picture V z 1=1 := picture_one (by decide) (by decide) t1
  have t2 : z 2=1 := w0.atOne
  have y2 : picture V z 2=1 := picture_one (by decide) (by decide) t2
  have t3 : V (z 3)<1 := (w1.prior 1 (by decide))
  have y3 : picture V z 3=0 := picture_zero (by decide) (by decide) t3
  have t9 : z 9=1 := w1.atOne
  have y9 : picture V z 9=1 := picture_one (by decide) (by decide) t9
  have eq := p.initial
  cases hu : hasPole V (z 7) <;> cases hc : hasPole V (z 8)
  · rw [hu,hc] at eq
    exact (reject_qdsb00 (picture V z) y0 y1 y2 y3 y9 eq).elim
  · rw [hu,hc] at eq
    exact (reject_qdsb01 (picture V z) y0 y1 y2 y3 (pole_c hc) y9 eq).elim
  · rw [hu,hc] at eq
    exact (reject_qdsb10 (picture V z) y0 y1 y2 y3 (pole_u hu) y9 eq).elim
  · rw [hu,hc] at eq
    exact (reject_qdsb11 (picture V z) y0 y1 y2 y3 (pole_u hu) (pole_c hc) y9 eq).elim

#print axioms reduce_qdsb

theorem reduce_qdsg (p : Chart V true true R S z)
    (w0 : Axis V z topIdx 0) (w1 : Axis V z midIdx 2) (w2 : Axis V z oddIdx 1) : Corner V z true true := by
  have t0 : V (z 0)<1 := (w1.prior 0 (by decide))
  have y0 : picture V z 0=0 := picture_zero (by decide) (by decide) t0
  have t1 : V (z 1)<1 := (w2.prior 0 (by decide))
  have y1 : picture V z 1=0 := picture_zero (by decide) (by decide) t1
  have t2 : z 2=1 := w0.atOne
  have y2 : picture V z 2=1 := picture_one (by decide) (by decide) t2
  have t3 : V (z 3)<1 := (w1.prior 1 (by decide))
  have y3 : picture V z 3=0 := picture_zero (by decide) (by decide) t3
  have t4 : z 4=1 := w2.atOne
  have y4 : picture V z 4=1 := picture_one (by decide) (by decide) t4
  have t9 : z 9=1 := w1.atOne
  have y9 : picture V z 9=1 := picture_one (by decide) (by decide) t9
  have eq := p.initial
  cases hu : hasPole V (z 7) <;> cases hc : hasPole V (z 8)
  · rw [hu,hc] at eq
    exact (reject_qdsg00 (picture V z) y0 y1 y2 y3 y4 y9 eq).elim
  · rw [hu,hc] at eq
    exact (reject_qdsg01 (picture V z) y0 y1 y2 y3 y4 (pole_c hc) y9 eq).elim
  · rw [hu,hc] at eq
    exact (reject_qdsg10 (picture V z) y0 y1 y2 y3 y4 (pole_u hu) y9 eq).elim
  · rw [hu,hc] at eq
    exact (reject_qdsg11 (picture V z) y0 y1 y2 y3 y4 (pole_u hu) (pole_c hc) y9 eq).elim

#print axioms reduce_qdsg

theorem reduce_qdsr (p : Chart V true true R S z)
    (w0 : Axis V z topIdx 0) (w1 : Axis V z midIdx 2) (w2 : Axis V z oddIdx 2) : Corner V z true true := by
  have t0 : V (z 0)<1 := (w1.prior 0 (by decide))
  have y0 : picture V z 0=0 := picture_zero (by decide) (by decide) t0
  have t1 : V (z 1)<1 := (w2.prior 0 (by decide))
  have y1 : picture V z 1=0 := picture_zero (by decide) (by decide) t1
  have t2 : z 2=1 := w0.atOne
  have y2 : picture V z 2=1 := picture_one (by decide) (by decide) t2
  have t3 : V (z 3)<1 := (w1.prior 1 (by decide))
  have y3 : picture V z 3=0 := picture_zero (by decide) (by decide) t3
  have t4 : V (z 4)<1 := (w2.prior 1 (by decide))
  have y4 : picture V z 4=0 := picture_zero (by decide) (by decide) t4
  have t9 : z 9=1 := w1.atOne
  have y9 : picture V z 9=1 := picture_one (by decide) (by decide) t9
  have t10 : z 10=1 := w2.atOne
  have y10 : picture V z 10=1 := picture_one (by decide) (by decide) t10
  have eq := p.initial
  cases hu : hasPole V (z 7) <;> cases hc : hasPole V (z 8)
  · rw [hu,hc] at eq
    exact (reject_qdsr00 (picture V z) y0 y1 y2 y3 y4 y9 y10 eq).elim
  · rw [hu,hc] at eq
    exact (reject_qdsr01 (picture V z) y0 y1 y2 y3 y4 (pole_c hc) y9 y10 eq).elim
  · rw [hu,hc] at eq
    exact (reject_qdsr10 (picture V z) y0 y1 y2 y3 y4 (pole_u hu) y9 y10 eq).elim
  · rw [hu,hc] at eq
    exact (reject_qdsr11 (picture V z) y0 y1 y2 y3 y4 (pole_u hu) (pole_c hc) y9 y10 eq).elim

#print axioms reduce_qdsr
end
end MultiplicationBudget.BReflection.Balanced
