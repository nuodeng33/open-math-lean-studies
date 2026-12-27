import FirstPoleTiedTests
import FirstPoleTiedCellsQG01
import FirstPoleTiedCellsQC03
import FirstPoleTiedCellsQR03
import FirstPoleTiedCellsQC04
import FirstPoleTiedCellsQG02

/-! Retain only the necessary residue conditions for the qxa charts. Both affine parameters may have a pole. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 9600000

open IsLocalRing
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {z : Fin 11 → K} {R S : K} [CharP (ResidueField V.valuationSubring) 31]

theorem reduce_qxab (p : Chart V true true R S z)
    (w0 : Axis V z topIdx 1) (w1 : Axis V z midIdx 0) (w2 : Axis V z oddIdx 0) : Corner V z true true := by
  have t0 : z 0=1 := w1.atOne
  have y0 : picture V z 0=1 := picture_one (by decide) (by decide) t0
  have t1 : z 1=1 := w2.atOne
  have y1 : picture V z 1=1 := picture_one (by decide) (by decide) t1
  have t2 : V (z 2)<1 := (w0.prior 0 (by decide))
  have y2 : picture V z 2=0 := picture_zero (by decide) (by decide) t2
  have t5 : z 5=1 := w0.atOne
  have y5 : picture V z 5=1 := picture_one (by decide) (by decide) t5
  have eq := p.initial
  cases hu : hasPole V (z 7) <;> cases hc : hasPole V (z 8)
  · rw [hu,hc] at eq
    have e8 : picture V z 8=0 := by
      by_contra bad
      exact reject_qxab00_c (picture V z) y0 y1 y2 y5 bad eq
    have t8 : V (z 8)<1 := small_c hc e8
    have e6 : picture V z 6=0 := by
      by_contra bad
      exact reject_qxab00_t (picture V z) y0 y1 y2 y5 bad eq
    have t6 : V (z 6)<1 := small_coord p (by decide) (by decide) e6
    exact .qxab t5 t0 t1 t2 (pole_false hu) t6 t8
  · rw [hu,hc] at eq
    exact (reject_qxab01 (picture V z) y0 y1 y2 y5 (pole_c hc) eq).elim
  · rw [hu,hc] at eq
    exact (reject_qxab10 (picture V z) y0 y1 y2 y5 (pole_u hu) eq).elim
  · rw [hu,hc] at eq
    exact (reject_qxab11 (picture V z) y0 y1 y2 y5 (pole_u hu) (pole_c hc) eq).elim

#print axioms reduce_qxab

theorem reduce_qxag (p : Chart V true true R S z)
    (w0 : Axis V z topIdx 1) (w1 : Axis V z midIdx 0) (w2 : Axis V z oddIdx 1) : Corner V z true true := by
  have t0 : z 0=1 := w1.atOne
  have y0 : picture V z 0=1 := picture_one (by decide) (by decide) t0
  have t1 : V (z 1)<1 := (w2.prior 0 (by decide))
  have y1 : picture V z 1=0 := picture_zero (by decide) (by decide) t1
  have t2 : V (z 2)<1 := (w0.prior 0 (by decide))
  have y2 : picture V z 2=0 := picture_zero (by decide) (by decide) t2
  have t4 : z 4=1 := w2.atOne
  have y4 : picture V z 4=1 := picture_one (by decide) (by decide) t4
  have t5 : z 5=1 := w0.atOne
  have y5 : picture V z 5=1 := picture_one (by decide) (by decide) t5
  have eq := p.initial
  cases hu : hasPole V (z 7) <;> cases hc : hasPole V (z 8)
  · rw [hu,hc] at eq
    exact (reject_qxag00 (picture V z) y0 y1 y2 y4 y5 eq).elim
  · rw [hu,hc] at eq
    exact (reject_qxag01 (picture V z) y0 y1 y2 y4 y5 (pole_c hc) eq).elim
  · rw [hu,hc] at eq
    exact (reject_qxag10 (picture V z) y0 y1 y2 y4 y5 (pole_u hu) eq).elim
  · rw [hu,hc] at eq
    exact (reject_qxag11 (picture V z) y0 y1 y2 y4 y5 (pole_u hu) (pole_c hc) eq).elim

#print axioms reduce_qxag

theorem reduce_qxar (p : Chart V true true R S z)
    (w0 : Axis V z topIdx 1) (w1 : Axis V z midIdx 0) (w2 : Axis V z oddIdx 2) : Corner V z true true := by
  have t0 : z 0=1 := w1.atOne
  have y0 : picture V z 0=1 := picture_one (by decide) (by decide) t0
  have t1 : V (z 1)<1 := (w2.prior 0 (by decide))
  have y1 : picture V z 1=0 := picture_zero (by decide) (by decide) t1
  have t2 : V (z 2)<1 := (w0.prior 0 (by decide))
  have y2 : picture V z 2=0 := picture_zero (by decide) (by decide) t2
  have t4 : V (z 4)<1 := (w2.prior 1 (by decide))
  have y4 : picture V z 4=0 := picture_zero (by decide) (by decide) t4
  have t5 : z 5=1 := w0.atOne
  have y5 : picture V z 5=1 := picture_one (by decide) (by decide) t5
  have t10 : z 10=1 := w2.atOne
  have y10 : picture V z 10=1 := picture_one (by decide) (by decide) t10
  have eq := p.initial
  cases hu : hasPole V (z 7) <;> cases hc : hasPole V (z 8)
  · rw [hu,hc] at eq
    exact (reject_qxar00 (picture V z) y0 y1 y2 y4 y5 y10 eq).elim
  · rw [hu,hc] at eq
    exact (reject_qxar01 (picture V z) y0 y1 y2 y4 y5 (pole_c hc) y10 eq).elim
  · rw [hu,hc] at eq
    have e8 : picture V z 8=0 := by
      by_contra bad
      exact reject_qxar10_c (picture V z) y0 y1 y2 y4 y5 (pole_u hu) y10 bad eq
    have t8 : V (z 8)<1 := small_c hc e8
    have e3 : picture V z 3=0 := by
      by_contra bad
      exact reject_qxar10_f (picture V z) y0 y1 y2 y4 y5 (pole_u hu) y10 bad eq
    have t3 : V (z 3)<1 := small_coord p (by decide) (by decide) e3
    have e9 : picture V z 9=0 := by
      by_contra bad
      exact reject_qxar10_s (picture V z) y0 y1 y2 y4 y5 (pole_u hu) y10 bad eq
    have t9 : V (z 9)<1 := small_coord p (by decide) (by decide) e9
    have e6 : picture V z 6=0 := by
      by_contra bad
      exact reject_qxar10_t (picture V z) y0 y1 y2 y4 y5 (pole_u hu) y10 bad eq
    have t6 : V (z 6)<1 := small_coord p (by decide) (by decide) e6
    exact .qxar t5 t0 t10 t2 t1 t4 (pole_true hu) t3 t6 t8 t9
  · rw [hu,hc] at eq
    exact (reject_qxar11 (picture V z) y0 y1 y2 y4 y5 (pole_u hu) (pole_c hc) y10 eq).elim

#print axioms reduce_qxar
end
end MultiplicationBudget.BReflection.Balanced
