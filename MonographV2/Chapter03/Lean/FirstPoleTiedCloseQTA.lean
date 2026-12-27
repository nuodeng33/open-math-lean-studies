import FirstPoleTiedTests
import FirstPoleTiedCellsQR02
import FirstPoleTiedTestB
import FirstPoleTiedCellsQG00
import FirstPoleTiedTestA
import FirstPoleTiedCellsQG01
import FirstPoleTiedCellsQC01

/-! Retain only the necessary residue conditions for the qta charts. Both affine parameters may have a pole. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 9600000

open IsLocalRing
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {z : Fin 11 → K} {R S : K} [CharP (ResidueField V.valuationSubring) 31]

theorem reduce_qtab (p : Chart V true true R S z)
    (w0 : Axis V z topIdx 2) (w1 : Axis V z midIdx 0) (w2 : Axis V z oddIdx 0) : Corner V z true true := by
  have t0 : z 0=1 := w1.atOne
  have y0 : picture V z 0=1 := picture_one (by decide) (by decide) t0
  have t1 : z 1=1 := w2.atOne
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
    exact (reject_qtab00 (picture V z) y0 y1 y2 y5 y6 eq).elim
  · rw [hu,hc] at eq
    have e3 : picture V z 3=0 := by
      by_contra bad
      exact reject_qtab01_f (picture V z) y0 y1 y2 y5 y6 (pole_c hc) bad eq
    have t3 : V (z 3)<1 := small_coord p (by decide) (by decide) e3
    have e4 : picture V z 4=0 := by
      by_contra bad
      exact reject_qtab01_g (picture V z) y0 y1 y2 y5 y6 (pole_c hc) bad eq
    have t4 : V (z 4)<1 := small_coord p (by decide) (by decide) e4
    have e10 : picture V z 10=0 := by
      by_contra bad
      exact reject_qtab01_r (picture V z) y0 y1 y2 y5 y6 (pole_c hc) bad eq
    have t10 : V (z 10)<1 := small_coord p (by decide) (by decide) e10
    have e9 : picture V z 9=0 := by
      by_contra bad
      exact reject_qtab01_s (picture V z) y0 y1 y2 y5 y6 (pole_c hc) bad eq
    have t9 : V (z 9)<1 := small_coord p (by decide) (by decide) e9
    exact .qtab t6 t0 t1 t2 t5 (pole_true hc) t3 t4 t9 t10
  · rw [hu,hc] at eq
    exact (reject_qtab10 (picture V z) y0 y1 y2 y5 y6 (pole_u hu) eq).elim
  · rw [hu,hc] at eq
    have e3 : picture V z 3=0 := by
      by_contra bad
      exact reject_qtab11_f (picture V z) y0 y1 y2 y5 y6 (pole_u hu) (pole_c hc) bad eq
    have t3 : V (z 3)<1 := small_coord p (by decide) (by decide) e3
    have e4 : picture V z 4=0 := by
      by_contra bad
      exact reject_qtab11_g (picture V z) y0 y1 y2 y5 y6 (pole_u hu) (pole_c hc) bad eq
    have t4 : V (z 4)<1 := small_coord p (by decide) (by decide) e4
    have e10 : picture V z 10=0 := by
      by_contra bad
      exact reject_qtab11_r (picture V z) y0 y1 y2 y5 y6 (pole_u hu) (pole_c hc) bad eq
    have t10 : V (z 10)<1 := small_coord p (by decide) (by decide) e10
    have e9 : picture V z 9=0 := by
      by_contra bad
      exact reject_qtab11_s (picture V z) y0 y1 y2 y5 y6 (pole_u hu) (pole_c hc) bad eq
    have t9 : V (z 9)<1 := small_coord p (by decide) (by decide) e9
    exact .qtab t6 t0 t1 t2 t5 (pole_true hc) t3 t4 t9 t10

#print axioms reduce_qtab

theorem reduce_qtag (p : Chart V true true R S z)
    (w0 : Axis V z topIdx 2) (w1 : Axis V z midIdx 0) (w2 : Axis V z oddIdx 1) : Corner V z true true := by
  have t0 : z 0=1 := w1.atOne
  have y0 : picture V z 0=1 := picture_one (by decide) (by decide) t0
  have t1 : V (z 1)<1 := (w2.prior 0 (by decide))
  have y1 : picture V z 1=0 := picture_zero (by decide) (by decide) t1
  have t2 : V (z 2)<1 := (w0.prior 0 (by decide))
  have y2 : picture V z 2=0 := picture_zero (by decide) (by decide) t2
  have t4 : z 4=1 := w2.atOne
  have y4 : picture V z 4=1 := picture_one (by decide) (by decide) t4
  have t5 : V (z 5)<1 := (w0.prior 1 (by decide))
  have y5 : picture V z 5=0 := picture_zero (by decide) (by decide) t5
  have t6 : z 6=1 := w0.atOne
  have y6 : picture V z 6=1 := picture_one (by decide) (by decide) t6
  have eq := p.initial
  cases hu : hasPole V (z 7) <;> cases hc : hasPole V (z 8)
  · rw [hu,hc] at eq
    exact (reject_qtag00 (picture V z) y0 y1 y2 y4 y5 y6 eq).elim
  · rw [hu,hc] at eq
    exact (reject_qtag01 (picture V z) y0 y1 y2 y4 y5 y6 (pole_c hc) eq).elim
  · rw [hu,hc] at eq
    exact (reject_qtag10 (picture V z) y0 y1 y2 y4 y5 y6 (pole_u hu) eq).elim
  · rw [hu,hc] at eq
    exact (reject_qtag11 (picture V z) y0 y1 y2 y4 y5 y6 (pole_u hu) (pole_c hc) eq).elim

#print axioms reduce_qtag

theorem reduce_qtar (p : Chart V true true R S z)
    (w0 : Axis V z topIdx 2) (w1 : Axis V z midIdx 0) (w2 : Axis V z oddIdx 2) : Corner V z true true := by
  have t0 : z 0=1 := w1.atOne
  have y0 : picture V z 0=1 := picture_one (by decide) (by decide) t0
  have t1 : V (z 1)<1 := (w2.prior 0 (by decide))
  have y1 : picture V z 1=0 := picture_zero (by decide) (by decide) t1
  have t2 : V (z 2)<1 := (w0.prior 0 (by decide))
  have y2 : picture V z 2=0 := picture_zero (by decide) (by decide) t2
  have t4 : V (z 4)<1 := (w2.prior 1 (by decide))
  have y4 : picture V z 4=0 := picture_zero (by decide) (by decide) t4
  have t5 : V (z 5)<1 := (w0.prior 1 (by decide))
  have y5 : picture V z 5=0 := picture_zero (by decide) (by decide) t5
  have t6 : z 6=1 := w0.atOne
  have y6 : picture V z 6=1 := picture_one (by decide) (by decide) t6
  have t10 : z 10=1 := w2.atOne
  have y10 : picture V z 10=1 := picture_one (by decide) (by decide) t10
  have eq := p.initial
  cases hu : hasPole V (z 7) <;> cases hc : hasPole V (z 8)
  · rw [hu,hc] at eq
    exact (reject_qtar00 (picture V z) y0 y1 y2 y4 y5 y6 y10 eq).elim
  · rw [hu,hc] at eq
    exact (reject_qtar01 (picture V z) y0 y1 y2 y4 y5 y6 (pole_c hc) y10 eq).elim
  · rw [hu,hc] at eq
    exact (reject_qtar10 (picture V z) y0 y1 y2 y4 y5 y6 (pole_u hu) y10 eq).elim
  · rw [hu,hc] at eq
    exact (reject_qtar11 (picture V z) y0 y1 y2 y4 y5 y6 (pole_u hu) (pole_c hc) y10 eq).elim

#print axioms reduce_qtar
end
end MultiplicationBudget.BReflection.Balanced
