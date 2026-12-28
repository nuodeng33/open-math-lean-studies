import SourceDimension

/-! Pass from algebraic rank of the coordinate set to the actual
transcendence degree of its generated field over the rationals. -/
namespace MultiplicationBudget.BReflection.SourceDimension
open Set QuarterRank Cardinal
noncomputable section
variable {E : Type} [Field E] [Algebra ℚ E]

theorem field_degree_of_rank {S : Set E} {n : ℕ} (h : trRank S ≤ n) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S) ≤ n := by
  let K := IntermediateField.adjoin ℚ S
  obtain ⟨ι,x,hx⟩ := exists_isTranscendenceBasis' ℚ K
  by_contra! h₀
  change (n : Cardinal) < Algebra.trdeg ℚ K at h₀
  rw [←hx.cardinalMk_eq_trdeg] at h₀
  have he : #(Fin (n+1)) ≤ #ι := by
    rw [mk_fin,Nat.cast_add_one]
    exact natCast_add_one_le_iff.mpr h₀
  obtain ⟨e⟩ := he
  have hi : AlgebraicIndependent ℚ (K.val ∘ (x ∘ e)) :=
    (hx.1.comp e e.injective).map' K.val.injective
  have hh : ((n+1:ℕ):ℕ∞) ≤ trRank S :=
    readout_rank hi (fun i => (x (e i)).property)
  exact (Nat.not_succ_le_self n) (ENat.natCast_le_natCast.mp (hh.trans h))

#print axioms field_degree_of_rank
end
end MultiplicationBudget.BReflection.SourceDimension
