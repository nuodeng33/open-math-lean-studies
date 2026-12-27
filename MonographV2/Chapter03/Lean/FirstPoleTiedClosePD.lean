import FirstPoleTiedTests
import FirstPoleTiedCellsPX00
import FirstPoleTiedCellsPR00
import FirstPoleTiedCellsPC00
import FirstPoleTiedCellsPR01

/-! Retain only the necessary residue conditions for the pd charts. Both affine parameters may have a pole. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 9600000

open IsLocalRing
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {z : Fin 11 → K} {R S : K} [CharP (ResidueField V.valuationSubring) 31]

theorem reduce_pdb (p : Chart V false true R S z)
    (w0 : Axis V z topIdx 0) (w1 : Axis V z oddIdx 0) : Corner V z false true := by
  have t1 : z 1=1 := w1.atOne
  have y1 : picture V z 1=1 := picture_one (by decide) (by decide) t1
  have t2 : z 2=1 := w0.atOne
  have y2 : picture V z 2=1 := picture_one (by decide) (by decide) t2
  have eq := p.initial
  cases hu : hasPole V (z 7) <;> cases hc : hasPole V (z 8)
  · exact .pdb t2 t1 (pole_false hu)
  · exact .pdb t2 t1 (pole_false hu)
  · rw [hu,hc] at eq
    exact (reject_pdb10 (picture V z) y1 y2 (pole_u hu) eq).elim
  · rw [hu,hc] at eq
    exact (reject_pdb11 (picture V z) y1 y2 (pole_u hu) (pole_c hc) eq).elim

#print axioms reduce_pdb

theorem reduce_pdg (p : Chart V false true R S z)
    (w0 : Axis V z topIdx 0) (w1 : Axis V z oddIdx 1) : Corner V z false true := by
  have t1 : V (z 1)<1 := (w1.prior 0 (by decide))
  have y1 : picture V z 1=0 := picture_zero (by decide) (by decide) t1
  have t2 : z 2=1 := w0.atOne
  have y2 : picture V z 2=1 := picture_one (by decide) (by decide) t2
  have t4 : z 4=1 := w1.atOne
  have y4 : picture V z 4=1 := picture_one (by decide) (by decide) t4
  have eq := p.initial
  cases hu : hasPole V (z 7) <;> cases hc : hasPole V (z 8)
  · rw [hu,hc] at eq
    exact (reject_pdg00 (picture V z) y1 y2 y4 eq).elim
  · rw [hu,hc] at eq
    exact (reject_pdg01 (picture V z) y1 y2 y4 (pole_c hc) eq).elim
  · rw [hu,hc] at eq
    exact (reject_pdg10 (picture V z) y1 y2 y4 (pole_u hu) eq).elim
  · rw [hu,hc] at eq
    exact (reject_pdg11 (picture V z) y1 y2 y4 (pole_u hu) (pole_c hc) eq).elim

#print axioms reduce_pdg

theorem reduce_pdr (p : Chart V false true R S z)
    (w0 : Axis V z topIdx 0) (w1 : Axis V z oddIdx 2) : Corner V z false true := by
  have t1 : V (z 1)<1 := (w1.prior 0 (by decide))
  have y1 : picture V z 1=0 := picture_zero (by decide) (by decide) t1
  have t2 : z 2=1 := w0.atOne
  have y2 : picture V z 2=1 := picture_one (by decide) (by decide) t2
  have t4 : V (z 4)<1 := (w1.prior 1 (by decide))
  have y4 : picture V z 4=0 := picture_zero (by decide) (by decide) t4
  have t10 : z 10=1 := w1.atOne
  have y10 : picture V z 10=1 := picture_one (by decide) (by decide) t10
  have eq := p.initial
  cases hu : hasPole V (z 7) <;> cases hc : hasPole V (z 8)
  · rw [hu,hc] at eq
    exact (reject_pdr00 (picture V z) y1 y2 y4 y10 eq).elim
  · rw [hu,hc] at eq
    exact (reject_pdr01 (picture V z) y1 y2 y4 (pole_c hc) y10 eq).elim
  · rw [hu,hc] at eq
    exact (reject_pdr10 (picture V z) y1 y2 y4 (pole_u hu) y10 eq).elim
  · rw [hu,hc] at eq
    exact (reject_pdr11 (picture V z) y1 y2 y4 (pole_u hu) (pole_c hc) y10 eq).elim

#print axioms reduce_pdr
end
end MultiplicationBudget.BReflection.Balanced
