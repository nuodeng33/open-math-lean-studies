import FirstPoleTiedTests
import FirstPoleTiedCellsQC04
import FirstPoleTiedCellsQG02
import FirstPoleTiedCellsQG03
import FirstPoleTiedCellsQC05

/-! Retain only the necessary residue conditions for the qxs charts. Both affine parameters may have a pole. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 9600000

open IsLocalRing
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {z : Fin 11 → K} {R S : K} [CharP (ResidueField V.valuationSubring) 31]

theorem reduce_qxsb (p : Chart V true true R S z)
    (w0 : Axis V z topIdx 1) (w1 : Axis V z midIdx 2) (w2 : Axis V z oddIdx 0) : Corner V z true true := by
  have t0 : V (z 0)<1 := (w1.prior 0 (by decide))
  have y0 : picture V z 0=0 := picture_zero (by decide) (by decide) t0
  have t1 : z 1=1 := w2.atOne
  have y1 : picture V z 1=1 := picture_one (by decide) (by decide) t1
  have t2 : V (z 2)<1 := (w0.prior 0 (by decide))
  have y2 : picture V z 2=0 := picture_zero (by decide) (by decide) t2
  have t3 : V (z 3)<1 := (w1.prior 1 (by decide))
  have y3 : picture V z 3=0 := picture_zero (by decide) (by decide) t3
  have t5 : z 5=1 := w0.atOne
  have y5 : picture V z 5=1 := picture_one (by decide) (by decide) t5
  have t9 : z 9=1 := w1.atOne
  have y9 : picture V z 9=1 := picture_one (by decide) (by decide) t9
  have eq := p.initial
  cases hu : hasPole V (z 7) <;> cases hc : hasPole V (z 8)
  · rw [hu,hc] at eq
    exact (reject_qxsb00 (picture V z) y0 y1 y2 y3 y5 y9 eq).elim
  · rw [hu,hc] at eq
    exact (reject_qxsb01 (picture V z) y0 y1 y2 y3 y5 (pole_c hc) y9 eq).elim
  · rw [hu,hc] at eq
    have e8 : picture V z 8=0 := by
      by_contra bad
      exact reject_qxsb10_c (picture V z) y0 y1 y2 y3 y5 (pole_u hu) y9 bad eq
    have t8 : V (z 8)<1 := small_c hc e8
    have e4 : picture V z 4=0 := by
      by_contra bad
      exact reject_qxsb10_g (picture V z) y0 y1 y2 y3 y5 (pole_u hu) y9 bad eq
    have t4 : V (z 4)<1 := small_coord p (by decide) (by decide) e4
    have e10 : picture V z 10=0 := by
      by_contra bad
      exact reject_qxsb10_r (picture V z) y0 y1 y2 y3 y5 (pole_u hu) y9 bad eq
    have t10 : V (z 10)<1 := small_coord p (by decide) (by decide) e10
    have e6 : picture V z 6=0 := by
      by_contra bad
      exact reject_qxsb10_t (picture V z) y0 y1 y2 y3 y5 (pole_u hu) y9 bad eq
    have t6 : V (z 6)<1 := small_coord p (by decide) (by decide) e6
    exact .qxsb t5 t9 t1 t2 t0 t3 (pole_true hu) t4 t6 t8 t10
  · rw [hu,hc] at eq
    exact (reject_qxsb11 (picture V z) y0 y1 y2 y3 y5 (pole_u hu) (pole_c hc) y9 eq).elim

#print axioms reduce_qxsb

theorem reduce_qxsg (p : Chart V true true R S z)
    (w0 : Axis V z topIdx 1) (w1 : Axis V z midIdx 2) (w2 : Axis V z oddIdx 1) : Corner V z true true := by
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
  have t5 : z 5=1 := w0.atOne
  have y5 : picture V z 5=1 := picture_one (by decide) (by decide) t5
  have t9 : z 9=1 := w1.atOne
  have y9 : picture V z 9=1 := picture_one (by decide) (by decide) t9
  have eq := p.initial
  cases hu : hasPole V (z 7) <;> cases hc : hasPole V (z 8)
  · rw [hu,hc] at eq
    exact (reject_qxsg00 (picture V z) y0 y1 y2 y3 y4 y5 y9 eq).elim
  · rw [hu,hc] at eq
    exact (reject_qxsg01 (picture V z) y0 y1 y2 y3 y4 y5 (pole_c hc) y9 eq).elim
  · rw [hu,hc] at eq
    exact (reject_qxsg10 (picture V z) y0 y1 y2 y3 y4 y5 (pole_u hu) y9 eq).elim
  · rw [hu,hc] at eq
    exact (reject_qxsg11 (picture V z) y0 y1 y2 y3 y4 y5 (pole_u hu) (pole_c hc) y9 eq).elim

#print axioms reduce_qxsg

theorem reduce_qxsr (p : Chart V true true R S z)
    (w0 : Axis V z topIdx 1) (w1 : Axis V z midIdx 2) (w2 : Axis V z oddIdx 2) : Corner V z true true := by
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
  have t5 : z 5=1 := w0.atOne
  have y5 : picture V z 5=1 := picture_one (by decide) (by decide) t5
  have t9 : z 9=1 := w1.atOne
  have y9 : picture V z 9=1 := picture_one (by decide) (by decide) t9
  have t10 : z 10=1 := w2.atOne
  have y10 : picture V z 10=1 := picture_one (by decide) (by decide) t10
  have eq := p.initial
  cases hu : hasPole V (z 7) <;> cases hc : hasPole V (z 8)
  · rw [hu,hc] at eq
    exact (reject_qxsr00 (picture V z) y0 y1 y2 y3 y4 y5 y9 y10 eq).elim
  · rw [hu,hc] at eq
    exact (reject_qxsr01 (picture V z) y0 y1 y2 y3 y4 y5 (pole_c hc) y9 y10 eq).elim
  · rw [hu,hc] at eq
    exact (reject_qxsr10 (picture V z) y0 y1 y2 y3 y4 y5 (pole_u hu) y9 y10 eq).elim
  · rw [hu,hc] at eq
    exact (reject_qxsr11 (picture V z) y0 y1 y2 y3 y4 y5 (pole_u hu) (pole_c hc) y9 y10 eq).elim

#print axioms reduce_qxsr
end
end MultiplicationBudget.BReflection.Balanced
