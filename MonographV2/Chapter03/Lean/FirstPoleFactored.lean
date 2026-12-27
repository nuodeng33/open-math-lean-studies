import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.RingTheory.Polynomial.IsIntegral
import FirstPoleAlgebraicSpan

/-! Factor choice and monic division over an algebraic span. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2150000
set_option maxRecDepth 20000

open MultiplicationBudget.BReflection.QuarterRank
variable {E : Type} [Field E] [CharZero E] {D : IntermediateField ℚ E}

namespace written

variable {P Q : E[X]}

theorem descend (hp : written D P) : ∃ f : Polynomial D, f.map (algebraMap D E)=P :=
  (Polynomial.mem_map_range (algebraMap D E)).mpr (fun i => ⟨⟨P.coeff i,hp i⟩,rfl⟩)

theorem lifted (f : Polynomial D) : written D (f.map (algebraMap D E)) := by
  intro i
  rw [coeff_map]
  exact (f.coeff i).property

theorem divide (p : written D P) (q : written D Q) (hq : Q.Monic) :
    written D (P/ₘQ) ∧ written D (P%ₘQ) := by
  obtain ⟨f,rfl⟩ := p.descend
  obtain ⟨g,rfl⟩ := q.descend
  have hg := monic_map_iff.mp hq
  rw [←map_divByMonic _ hg,←map_modByMonic _ hg]
  exact ⟨lifted _,lifted _⟩

theorem monic_factor {S : Set E} (p : written (algSpan S) P)
    (hp : P.Monic) (hq : Q.Monic) (h : Q ∣ P) : written (algSpan S) Q := by
  obtain ⟨f,rfl⟩ := p.descend
  exact fun i => algSpan_integral (Polynomial.isIntegral_coeff_of_dvd f Q
    (monic_map_iff.mp hp) hq h i)

theorem factor {S : Set E} (p : written (algSpan S) P)
    (hp : P≠0) (hq : Q.Monic) (h : Q ∣ P) : written (algSpan S) Q := by
  have l : P.leadingCoeff∈algSpan S := p P.natDegree
  exact (p.mul (const ((algSpan S).inv_mem l))).monic_factor
    (monic_mul_leadingCoeff_inv hp) hq (dvd_mul_of_dvd_left h _)

theorem bezout (p : written D P) (q : written D Q) (h : IsCoprime P Q) :
    ∃ A B : E[X], written D A ∧ written D B ∧ A*P+B*Q=1 := by
  obtain ⟨f,rfl⟩ := p.descend
  obtain ⟨g,rfl⟩ := q.descend
  obtain ⟨a,b,e⟩ := (Polynomial.isCoprime_map (algebraMap D E)).mp h
  refine ⟨_,_,lifted a,lifted b,?_⟩
  rw [←Polynomial.map_mul,←Polynomial.map_mul,←Polynomial.map_add,e,Polynomial.map_one]

#print axioms divide
#print axioms factor
#print axioms bezout
end written
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
