import FirstPoleRead
import FirstPoleColumns

/-! Subfield membership with a weight. The weight is meaningful
modulo two, so shifts by an even number change no coefficient. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 18000
variable {K : Type} [Field K] {A : ValuationSubring K}
  [CharZero (ResidueField A)] {τ : K} {D : IntermediateField ℚ (ResidueField A)}

def known (A : ValuationSubring K) [CharZero (ResidueField A)] (τ : K)
    (D : IntermediateField ℚ (ResidueField A)) (i : ℕ) (z : K) :=
  (parityGrade A.valuation (A.valuation τ)).pure i z ∧ layer A τ i z ∈ D

theorem tracked.known_at {P : K[X]} (p : tracked A τ D P) (i : ℕ) :
    known A τ D i (P.coeff i) := ⟨p.1 i,p.2 i⟩

theorem known.cast {i j : ℕ} {x : K} (e : i%2=j%2) (a : known A τ D i x) :
    known A τ D j x := by
  refine ⟨⟨a.1.1,fun h => a.1.2 (e.trans h)⟩,?_⟩
  rw [layer,←e]
  exact a.2

theorem known.zero (A : ValuationSubring K) [CharZero (ResidueField A)] (τ : K)
    (D : IntermediateField ℚ (ResidueField A)) (i : ℕ) : known A τ D i 0 :=
  ⟨(parityGrade A.valuation (A.valuation τ)).zero i,by rw [layer_zero];exact D.zero_mem⟩

theorem known.one (A : ValuationSubring K) [CharZero (ResidueField A)] (τ : K)
    (D : IntermediateField ℚ (ResidueField A)) : known A τ D 0 1 :=
  ⟨(parityGrade A.valuation (A.valuation τ)).one,
    by rw [layer_even _ _ (by decide),red_one];exact D.one_mem⟩

theorem known.add {i : ℕ} {x y : K} (hτ : τ≠0)
    (a : known A τ D i x) (b : known A τ D i y) : known A τ D i (x+y) := by
  let g := parityGrade A.valuation (A.valuation τ)
  refine ⟨g.add a.1 b.1,?_⟩
  rw [layer_add hτ a.1 b.1]
  exact D.add_mem a.2 b.2

theorem known.sub {i : ℕ} {x y : K} (hτ : τ≠0)
    (a : known A τ D i x) (b : known A τ D i y) : known A τ D i (x-y) := by
  let g := parityGrade A.valuation (A.valuation τ)
  refine ⟨by rw [sub_eq_add_neg];exact g.add a.1 (g.neg b.1),?_⟩
  rw [layer_sub hτ a.1 b.1]
  exact D.sub_mem a.2 b.2

theorem known.neg {i : ℕ} {x : K} (hτ : τ≠0) (a : known A τ D i x) : known A τ D i (-x) := by
  rw [←zero_sub]
  exact known.sub hτ (known.zero A τ D i) a

theorem known.mul {i j : ℕ} {x y : K} (hτ : τ≠0) (hs : A.valuation τ<1)
    (a : known A τ D i x) (b : known A τ D j y) : known A τ D (i+j) (x*y) := by
  refine ⟨(parityGrade A.valuation (A.valuation τ)).mul a.1 b.1,?_⟩
  rw [layer_mul hτ hs a.1 b.1]
  split
  · exact D.zero_mem
  exact D.mul_mem a.2 b.2

theorem known.mono {i : ℕ} {x : K} (a : known A τ D i x) :
    tracked A τ D (C x*X^i) := by
  refine ⟨(parityGrade A.valuation (A.valuation τ)).mono a.1,?_⟩
  intro j
  rw [coeff_C_mul,coeff_X_pow]
  by_cases h : j=i
  · subst j
    rw [ite_eq_left rfl,mul_one]
    exact a.2
  rw [ite_eq_right h,mul_zero,layer_zero]
  exact D.zero_mem

theorem known.C {x : K} (a : known A τ D 0 x) : tracked A τ D (Polynomial.C x) := by
  simpa only [pow_zero,mul_one] using a.mono

theorem tracked.sub {P Q : K[X]} (hτ : τ≠0)
    (a : tracked A τ D P) (b : tracked A τ D Q) : tracked A τ D (P-Q) := by
  refine ⟨(parityGrade A.valuation (A.valuation τ)).good_sub a.1 b.1,?_⟩
  intro j
  rw [coeff_sub,layer_sub hτ (a.1 j) (b.1 j)]
  exact D.sub_mem (a.2 j) (b.2 j)

theorem known_cut {P V : K[X]} {i : ℕ} (hτ : τ≠0) (hs : A.valuation τ<1)
    (v0 : tracked A τ D V) (a : known A τ D i (P.coeff i))
    (b : known A τ D 8 (P.coeff 8)) : known A τ D i (cut V i P) := by
  have hv := known.mul hτ hs b (v0.known_at i)
  exact known.sub hτ a (known.cast (by omega) hv)

#print axioms known.cast
#print axioms known.mul
#print axioms known.mono
#print axioms tracked.sub
#print axioms known_cut
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
