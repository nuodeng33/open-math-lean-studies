import FirstPoleTangentBudget

/-! Eleven parameters for the visible part plus four parameters
for the divisibility equation cannot produce sixteen independent
even labels. All ranks here are evaluated on the actual labels. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2150000
set_option maxRecDepth 20000

open MultiplicationBudget.BReflection.QuarterRank
variable {E : Type} [Field E] [CharZero E] {D : IntermediateField ℚ E}

namespace Tangent

theorem exclude_labels {T V H P R J Z : E[X]} {ρ : E}
    (t : T.Monic) (nt : T.natDegree=6)
    (h : H≠0) (nh : H.natDegree≤4) (np : P.natDegree≤5)
    (rel : T∣H*P+J+C ρ)
    (target_eq : Z=R+T*P+T*T*V)
    (ind : AlgebraicIndependent ℚ (fun i : Fin 16 => Z.coeff i.val))
    (x : Fin 11 → E)
    (top : ∀ i, 3 ≤ i → T.coeff i∈algSpan (Set.range x))
    (v : written (algSpan (Set.range x)) V)
    (r : written (algSpan (Set.range x)) R)
    (dir : written (algSpan (Set.range x)) H)
    (j : written (algSpan (Set.range x)) J) : False := by
  rw [add_assoc] at rel
  obtain ⟨z,a,b⟩ := budget t nt h nh np rel top dir j
  let S := Set.range x ∪ Set.range z
  have incl : algSpan (Set.range x) ≤ algSpan S :=
    algSpan_mono (fun _ hh => algSpan_superset _ (Or.inl hh))
  have v' : written (algSpan S) V := fun i => incl (v i)
  have r' : written (algSpan S) R := fun i => incl (r i)
  have all : written (algSpan S) Z := by
    rw [target_eq]
    exact (r'.add (a.mul b)).add ((a.mul a).mul v')
  have le : (16 : ℕ∞) ≤ trRank S := algSpan_few ind (fun i => all i.val)
  have small : trRank S ≤ (11 : ℕ∞)+4 :=
    ((AlgebraicIndependent.matroid ℚ E).eRk_union_le_eRk_add_eRk _ _).trans
      (add_le_add (rank_range_le x) (rank_range_le z))
  exact (by decide : ¬ (16:ℕ∞)≤11+4) (le.trans small)

omit [CharZero E] in
theorem scaled_direction {T H P J : E[X]} {ρ : E}
    (u : E) (rel : T ∣ H*P+J+C ρ) :
    T ∣ C u*H*P+C u*J+C (u*ρ) := by
  rw [map_mul, mul_assoc (C u),←mul_add,←mul_add]
  exact dvd_mul_of_dvd_right rel _

#print axioms exclude_labels
#print axioms scaled_direction
end Tangent
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
