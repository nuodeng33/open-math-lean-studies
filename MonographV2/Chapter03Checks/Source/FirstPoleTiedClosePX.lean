import FirstPoleTiedTests
import FirstPoleTiedCellsPX01
import FirstPoleTiedCellsPR02
import FirstPoleTiedCellsPR03
import FirstPoleTiedCellsPX02
import FirstPoleTiedCellsPC01

/-! Retain only the necessary residue conditions for the px charts. Both affine parameters may have a pole. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 9600000

open IsLocalRing
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {z : Fin 11 → K} {R S : K} [CharP (ResidueField V.valuationSubring) 31]

theorem reduce_pxb (p : Chart V false true R S z)
    (w0 : Axis V z topIdx 1) (w1 : Axis V z oddIdx 0) : Corner V z false true := by
  have t1 : z 1=1 := w1.atOne
  have y1 : picture V z 1=1 := picture_one (by decide) (by decide) t1
  have t2 : V (z 2)<1 := (w0.prior 0 (by decide))
  have y2 : picture V z 2=0 := picture_zero (by decide) (by decide) t2
  have t5 : z 5=1 := w0.atOne
  have y5 : picture V z 5=1 := picture_one (by decide) (by decide) t5
  have eq := p.initial
  cases hu : hasPole V (z 7) <;> cases hc : hasPole V (z 8)
  · rw [hu,hc] at eq
    exact (reject_pxb00 (picture V z) y1 y2 y5 eq).elim
  · rw [hu,hc] at eq
    exact (reject_pxb01 (picture V z) y1 y2 y5 (pole_c hc) eq).elim
  · rw [hu,hc] at eq
    exact (reject_pxb10 (picture V z) y1 y2 y5 (pole_u hu) eq).elim
  · rw [hu,hc] at eq
    exact (reject_pxb11 (picture V z) y1 y2 y5 (pole_u hu) (pole_c hc) eq).elim

#print axioms reduce_pxb

theorem reduce_pxg (p : Chart V false true R S z)
    (w0 : Axis V z topIdx 1) (w1 : Axis V z oddIdx 1) : Corner V z false true := by
  have t1 : V (z 1)<1 := (w1.prior 0 (by decide))
  have y1 : picture V z 1=0 := picture_zero (by decide) (by decide) t1
  have t2 : V (z 2)<1 := (w0.prior 0 (by decide))
  have y2 : picture V z 2=0 := picture_zero (by decide) (by decide) t2
  have t4 : z 4=1 := w1.atOne
  have y4 : picture V z 4=1 := picture_one (by decide) (by decide) t4
  have t5 : z 5=1 := w0.atOne
  have y5 : picture V z 5=1 := picture_one (by decide) (by decide) t5
  have eq := p.initial
  cases hu : hasPole V (z 7) <;> cases hc : hasPole V (z 8)
  · rw [hu,hc] at eq
    exact (reject_pxg00 (picture V z) y1 y2 y4 y5 eq).elim
  · rw [hu,hc] at eq
    exact (reject_pxg01 (picture V z) y1 y2 y4 y5 (pole_c hc) eq).elim
  · rw [hu,hc] at eq
    exact (reject_pxg10 (picture V z) y1 y2 y4 y5 (pole_u hu) eq).elim
  · rw [hu,hc] at eq
    exact (reject_pxg11 (picture V z) y1 y2 y4 y5 (pole_u hu) (pole_c hc) eq).elim

#print axioms reduce_pxg

theorem reduce_pxr (p : Chart V false true R S z)
    (w0 : Axis V z topIdx 1) (w1 : Axis V z oddIdx 2) : Corner V z false true := by
  have t1 : V (z 1)<1 := (w1.prior 0 (by decide))
  have y1 : picture V z 1=0 := picture_zero (by decide) (by decide) t1
  have t2 : V (z 2)<1 := (w0.prior 0 (by decide))
  have y2 : picture V z 2=0 := picture_zero (by decide) (by decide) t2
  have t4 : V (z 4)<1 := (w1.prior 1 (by decide))
  have y4 : picture V z 4=0 := picture_zero (by decide) (by decide) t4
  have t5 : z 5=1 := w0.atOne
  have y5 : picture V z 5=1 := picture_one (by decide) (by decide) t5
  have t10 : z 10=1 := w1.atOne
  have y10 : picture V z 10=1 := picture_one (by decide) (by decide) t10
  have eq := p.initial
  cases hu : hasPole V (z 7) <;> cases hc : hasPole V (z 8)
  · rw [hu,hc] at eq
    exact (reject_pxr00 (picture V z) y1 y2 y4 y5 y10 eq).elim
  · rw [hu,hc] at eq
    exact (reject_pxr01 (picture V z) y1 y2 y4 y5 (pole_c hc) y10 eq).elim
  · rw [hu,hc] at eq
    exact (reject_pxr10 (picture V z) y1 y2 y4 y5 (pole_u hu) y10 eq).elim
  · rw [hu,hc] at eq
    exact (reject_pxr11 (picture V z) y1 y2 y4 y5 (pole_u hu) (pole_c hc) y10 eq).elim

#print axioms reduce_pxr
end
end MultiplicationBudget.BReflection.Balanced
