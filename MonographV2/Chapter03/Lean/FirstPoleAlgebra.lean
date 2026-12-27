import FirstPoleLayer

/-! Subfields containing the normalized coefficients of the two
divisions also contain all 31 independent target labels. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
open MultiplicationBudget.BReflection.QuarterRank
noncomputable section
set_option maxHeartbeats 1450000
set_option maxRecDepth 19000

variable {K : Type} [Field K] {V : ValuationSubring K}
  [CharZero (ResidueField V)] {τ : K} {D : IntermediateField ℚ (ResidueField V)}

def tracked (V : ValuationSubring K) [CharZero (ResidueField V)]
    (τ : K) (D : IntermediateField ℚ (ResidueField V)) (P : K[X]) :=
  (parityGrade V.valuation (V.valuation τ)).Good P ∧
    ∀ j, layer V τ j (P.coeff j) ∈ D

theorem tracked.add {P Q : K[X]} (hτ : τ ≠ 0)
    (a : tracked V τ D P) (b : tracked V τ D Q) : tracked V τ D (P+Q) := by
  refine ⟨(parityGrade V.valuation (V.valuation τ)).good_add a.1 b.1,?_⟩
  intro i
  rw [coeff_add,layer_add hτ (a.1 i) (b.1 i)]
  exact D.add_mem (a.2 i) (b.2 i)

theorem tracked.mul {P Q : K[X]} (hτ : τ ≠ 0) (hs : V.valuation τ<1)
    (a : tracked V τ D P) (b : tracked V τ D Q) : tracked V τ D (P*Q) := by
  refine ⟨(parityGrade V.valuation (V.valuation τ)).good_mul a.1 b.1,?_⟩
  intro i
  rw [layer_product hτ hs a.1 b.1]
  apply D.sum_mem
  intro j _
  split
  · exact D.zero_mem
  exact D.mul_mem (a.2 _) (b.2 _)

theorem tracked.eval_rows {T W L P B O Y : K[X]} (hτ : τ ≠ 0)
    (hs : V.valuation τ<1) (ht : T=L+B*W) (hy : O+T*P+T*T*B=Y)
    (a : tracked V τ D B) (b : tracked V τ D W) (c : tracked V τ D L)
    (d : tracked V τ D P) (e : tracked V τ D O) : tracked V τ D Y := by
  have t : tracked V τ D T := ht.symm ▸ c.add hτ (a.mul hτ hs b)
  rw [←hy]
  exact (e.add hτ (t.mul hτ hs d)).add hτ ((t.mul hτ hs t).mul hτ hs a)

variable [Algebra PencilField K]

theorem target_readout (V : ValuationSubring K) (x : AffineB.Fiber (target K dst₁)) (j : Fin 31) :
    layer V (parameter K) j.val ((AffineB.F x.val).coeff j.val) = red V (constants K j) := by
  change layer V (parameter K) j.val (values (AffineB.F x.val) j) = _
  rw [(AffineB.output_iff _ _).mp x.property,layer,target,scale]
  change red V (constants K j * parameter K ^ (j.val%2) / parameter K ^ (j.val%2)) = _
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ (parameter_ne K))]

theorem labels_mem (x : AffineB.Fiber (target K dst₁))
    (a : tracked V (parameter K) D (AffineB.F x.val)) :
    ∀ j : Fin 31, red V (constants K j) ∈ D := by
  intro j
  rw [←target_readout V x j]
  exact a.2 _

theorem too_few (hc : CenteredAtZero V.valuation) (x : AffineB.Fiber (target K dst₁))
    {n : ℕ} (z : Fin n → ResidueField V) (hn : n<31)
    (a : tracked V (parameter K) (IntermediateField.adjoin ℚ (Set.range z)) (AffineB.F x.val)) :
    False := by
  have h := (readout_rank (residual_labels hc) (labels_mem x a)).trans (rank_range_le z)
  exact (not_le.mpr hn) (by exact_mod_cast h)

#print axioms tracked.eval_rows
#print axioms target_readout
#print axioms too_few
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
