module

public import Ch6Upper.TypicalCostModel
public import Ch6Upper.RationalSemiProjection
public import MatrixCertificates.DegreeSixAlgebraic

/-! Rational semialgebraicity of `exactOutputs m r` and the rational polynomial
identity equivalence `NoIdentity m r ↔ (interior (exactOutputs m r)).Nonempty`
(`TYPICAL-COST.md` §1, p. 118). -/
@[expose] public section

namespace Ch6Upper.TypicalCost

open Set Filter Topology Polynomial MultiplicationBudget
open StructureCompetition.RealProjection
open scoped Classical
noncomputable section

abbrev GraphIndex (m r : ℕ) := Fin (r + 1) ⊕ Fin (width m)
abbrev GraphPolynomial (m r : ℕ) := MvPolynomial (GraphIndex m r) ℚ

def graphLead (m r : ℕ) : GraphPolynomial m r :=
  MvPolynomial.X (.inl (Fin.last r))

def graphRow (m r k : ℕ) : GraphPolynomial m r :=
  MvPolynomial.rename Sum.inr ((rawSymbolicQ m).coeff k) -
    if h : k < r + 1 then MvPolynomial.X (.inl ⟨k, h⟩) else 0

theorem graphRow_eval (m r k : ℕ) (v : Vec r) (z : Weights m) :
    MvPolynomial.aeval (Sum.elim v z) (graphRow m r k) =
      (rawReal m z).coeff k - paddedCoeff r v k := by
  unfold graphRow
  rw [map_sub, MvPolynomial.aeval_rename]
  have he : Sum.elim v z ∘ Sum.inr = z := rfl
  rw [he, ← raw_evalQ m z, Polynomial.coeff_map]
  congr 1
  unfold paddedCoeff
  split <;> simp

def rationalGraph (m r : ℕ) (u : GraphIndex m r → ℝ) : Prop :=
  MvPolynomial.aeval u (graphLead m r) ≠ 0 ∧
  ∀ k : Fin (max r (2 ^ m) + 1), MvPolynomial.aeval u (graphRow m r k.val) = 0

theorem rationalGraph_iff (m r : ℕ) (v : Vec r) (z : Weights m) :
    rationalGraph m r (Sum.elim v z) ↔ exactGraph m r (v, z) := by
  unfold rationalGraph exactGraph graphLead
  simp only [MvPolynomial.aeval_X, Sum.elim_inl, graphRow_eval, sub_eq_zero]

theorem rationalGraph_semi (m r : ℕ) : RatSemi (rationalGraph m r) := by
  let S : Finset (GraphPolynomial m r) :=
    insert (graphLead m r) (Finset.univ.image (fun k : Fin (max r (2 ^ m) + 1) =>
      graphRow m r k.val))
  refine ⟨S, ?_⟩
  intro x y h
  have hl := (h (graphLead m r) (Finset.mem_insert_self _ _)).zero
  unfold rationalGraph
  apply and_congr (not_congr hl)
  apply forall_congr'
  intro k
  exact (h _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k)))).zero

theorem actual_exact_ratSemi (m r : ℕ) :
    RatSemi (fun v : Vec r => v ∈ AlgebraicBoundary.exactOutputs m r) := by
  apply ((rationalGraph_semi m r).exists_fin (width m)).congr
  intro v
  constructor
  · rintro ⟨z, h⟩
    have hg := (rationalGraph_iff m r v z).mp h
    exact ⟨hg.1, (actual_outputs_iff m r v hg.1).mpr ⟨z, hg⟩⟩
  · rintro ⟨h0, h⟩
    obtain ⟨z, hz⟩ := (actual_outputs_iff m r v h0).mp h
    exact ⟨z, (rationalGraph_iff m r v z).mpr hz⟩

theorem rational_obstruction {ι : Type} {S : Set (ι → ℝ)}
    (hs : RatSemi (fun x => x ∈ S)) (hi : ¬ (interior S).Nonempty) :
    ∃ q : MvPolynomial ι ℚ, q ≠ 0 ∧ ∀ x ∈ S, MvPolynomial.aeval x q = 0 := by
  obtain ⟨F, hF⟩ := hs
  let G := F.filter (fun q => q ≠ 0)
  refine ⟨∏ q ∈ G, q, Finset.prod_ne_zero_iff.mpr (fun q hq => (Finset.mem_filter.mp hq).2), ?_⟩
  intro x hx
  by_contra hn
  have hne (q : MvPolynomial ι ℚ) (hq : q ∈ G) : MvPolynomial.aeval x q ≠ 0 := by
    intro hz
    apply hn
    rw [map_prod]
    exact Finset.prod_eq_zero hq hz
  have hloc : ∀ q ∈ F, ∀ᶠ y in 𝓝 x,
      SameSign (MvPolynomial.aeval x q) (MvPolynomial.aeval y q) := by
    intro q hq
    apply RatSemi.locally_sameSign
    by_cases hq0 : q = 0
    · exact Or.inl hq0
    · exact Or.inr (hne q (Finset.mem_filter.mpr ⟨hq, hq0⟩))
  have he := RatSemi.eventually_agrees_finset F x hloc
  have hN : S ∈ 𝓝 x := he.mono fun y hy =>
    (hF x y hy).mp hx
  exact hi ⟨x, mem_interior_iff_mem_nhds.mpr hN⟩

theorem actual_noIdentity_iff_open (m r : ℕ) :
    AlgebraicBoundary.NoIdentity m r ↔ (interior (AlgebraicBoundary.exactOutputs m r)).Nonempty := by
  constructor
  · intro h
    by_contra hi
    obtain ⟨q, hne, hq⟩ := rational_obstruction (actual_exact_ratSemi m r) hi
    exact hne (h q hq)
  · intro h
    exact AlgebraicBoundary.of_open isOpen_interior h interior_subset

end
end Ch6Upper.TypicalCost
