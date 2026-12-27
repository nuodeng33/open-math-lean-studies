import FirstPoleTiedTests
import FirstPoleTiedCellsPR01
import FirstPoleTiedCellsPR02
import FirstPoleTiedCellsPC00
import FirstPoleTiedCellsPC01

/-! Retain only the necessary residue conditions for the pt charts. Both affine parameters may have a pole. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 9600000

open IsLocalRing
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {z : Fin 11 → K} {R S : K} [CharP (ResidueField V.valuationSubring) 31]

theorem reduce_ptb (p : Chart V false true R S z)
    (w0 : Axis V z topIdx 2) (w1 : Axis V z oddIdx 0) : Corner V z false true := by
  have t1 : z 1=1 := w1.atOne
  have y1 : picture V z 1=1 := picture_one (by decide) (by decide) t1
  have t2 : V (z 2)<1 := (w0.prior 0 (by decide))
  have y2 : picture V z 2=0 := picture_zero (by decide) (by decide) t2
  have t5 : V (z 5)<1 := (w0.prior 1 (by decide))
  have y5 : picture V z 5=0 := picture_zero (by decide) (by decide) t5
  have t6 : z 6=1 := w0.atOne
  have y6 : picture V z 6=1 := picture_one (by decide) (by decide) t6
  have eq := p.initial
  cases hu : hasPole V (z 7) <;> cases hc : hasPole V (z 8)
  · rw [hu,hc] at eq
    exact (reject_ptb00 (picture V z) y1 y2 y5 y6 eq).elim
  · rw [hu,hc] at eq
    exact (reject_ptb01 (picture V z) y1 y2 y5 y6 (pole_c hc) eq).elim
  · rw [hu,hc] at eq
    exact (reject_ptb10 (picture V z) y1 y2 y5 y6 (pole_u hu) eq).elim
  · rw [hu,hc] at eq
    exact (reject_ptb11 (picture V z) y1 y2 y5 y6 (pole_u hu) (pole_c hc) eq).elim

#print axioms reduce_ptb

theorem reduce_ptg (p : Chart V false true R S z)
    (w0 : Axis V z topIdx 2) (w1 : Axis V z oddIdx 1) : Corner V z false true := by
  have t1 : V (z 1)<1 := (w1.prior 0 (by decide))
  have y1 : picture V z 1=0 := picture_zero (by decide) (by decide) t1
  have t2 : V (z 2)<1 := (w0.prior 0 (by decide))
  have y2 : picture V z 2=0 := picture_zero (by decide) (by decide) t2
  have t4 : z 4=1 := w1.atOne
  have y4 : picture V z 4=1 := picture_one (by decide) (by decide) t4
  have t5 : V (z 5)<1 := (w0.prior 1 (by decide))
  have y5 : picture V z 5=0 := picture_zero (by decide) (by decide) t5
  have t6 : z 6=1 := w0.atOne
  have y6 : picture V z 6=1 := picture_one (by decide) (by decide) t6
  have eq := p.initial
  cases hu : hasPole V (z 7) <;> cases hc : hasPole V (z 8)
  · rw [hu,hc] at eq
    exact (reject_ptg00 (picture V z) y1 y2 y4 y5 y6 eq).elim
  · rw [hu,hc] at eq
    exact (reject_ptg01 (picture V z) y1 y2 y4 y5 y6 (pole_c hc) eq).elim
  · rw [hu,hc] at eq
    exact (reject_ptg10 (picture V z) y1 y2 y4 y5 y6 (pole_u hu) eq).elim
  · rw [hu,hc] at eq
    exact (reject_ptg11 (picture V z) y1 y2 y4 y5 y6 (pole_u hu) (pole_c hc) eq).elim

#print axioms reduce_ptg

theorem reduce_ptr (p : Chart V false true R S z)
    (w0 : Axis V z topIdx 2) (w1 : Axis V z oddIdx 2) : Corner V z false true := by
  have t1 : V (z 1)<1 := (w1.prior 0 (by decide))
  have y1 : picture V z 1=0 := picture_zero (by decide) (by decide) t1
  have t2 : V (z 2)<1 := (w0.prior 0 (by decide))
  have y2 : picture V z 2=0 := picture_zero (by decide) (by decide) t2
  have t4 : V (z 4)<1 := (w1.prior 1 (by decide))
  have y4 : picture V z 4=0 := picture_zero (by decide) (by decide) t4
  have t5 : V (z 5)<1 := (w0.prior 1 (by decide))
  have y5 : picture V z 5=0 := picture_zero (by decide) (by decide) t5
  have t6 : z 6=1 := w0.atOne
  have y6 : picture V z 6=1 := picture_one (by decide) (by decide) t6
  have t10 : z 10=1 := w1.atOne
  have y10 : picture V z 10=1 := picture_one (by decide) (by decide) t10
  have eq := p.initial
  cases hu : hasPole V (z 7) <;> cases hc : hasPole V (z 8)
  · rw [hu,hc] at eq
    exact (reject_ptr00 (picture V z) y1 y2 y4 y5 y6 y10 eq).elim
  · rw [hu,hc] at eq
    exact (reject_ptr01 (picture V z) y1 y2 y4 y5 y6 (pole_c hc) y10 eq).elim
  · rw [hu,hc] at eq
    exact (reject_ptr10 (picture V z) y1 y2 y4 y5 y6 (pole_u hu) y10 eq).elim
  · rw [hu,hc] at eq
    exact (reject_ptr11 (picture V z) y1 y2 y4 y5 y6 (pole_u hu) (pole_c hc) y10 eq).elim

#print axioms reduce_ptr
end
end MultiplicationBudget.BReflection.Balanced
