import FirstPeakOcticJetExpansion
import FirstPeakOcticPairedReciprocal

/-! Read all eleven original equations at an integral free point. After separate normalizations each projected equation has positive residual order. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

open Residual
variable {K : Type} [Field K] [CharZero K]
    {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}
    {z : ℕ → K} {u b : Γ}

theorem gap_to_small {i : Fin 11} {t : Terms} {d : Γ}
    (e : gap v z i t d) (h : ∀ j, rows (NormalB.target (labels z)) (data z) j=0) :
    v ((sumTerms t).read z)<d := by
  rw [gap,exactRow,adjust_zero _ _ _ h,zero_sub,v.map_neg] at e
  exact e

theorem solution (g : Expansion v z u b)
    (h : ∀ j, rows (NormalB.target (labels z)) (data z) j=0) :
    Paired.Near v (principal (inputAt z)) u b := by
  constructor
  · rw [←read0]
    exact gap_to_small g.e0 h
  · rw [←read1]
    exact gap_to_small g.e1 h
  · rw [←read2]
    exact gap_to_small g.e2 h
  · rw [←read3]
    exact gap_to_small g.e3 h
  · rw [←read4]
    exact gap_to_small g.e4 h
  · rw [←read5]
    exact gap_to_small g.e5 h
  · rw [←read6]
    exact gap_to_small g.e6 h
  · rw [←read7]
    exact gap_to_small g.e7 h
  · rw [←read8]
    exact gap_to_small g.e8 h
  · rw [←read9]
    exact gap_to_small g.e9 h
  · rw [←read10]
    exact gap_to_small g.e10 h

theorem normalized_solution {A B : K} (ha : A≠0) (hb : B≠0)
    (g : Expansion v z (v A) (v B))
    (h : ∀ j, rows (NormalB.target (labels z)) (data z) j=0) :
    Paired.Near v (Paired.normalized (principal (inputAt z)) A B) 1 1 :=
  Paired.reduced v ha hb (solution g h)

#print axioms gap_to_small
#print axioms solution
#print axioms normalized_solution
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
