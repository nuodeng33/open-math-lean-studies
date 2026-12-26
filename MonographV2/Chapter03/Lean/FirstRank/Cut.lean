import QuarterRankGeometry
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! Incidence bounds by specialization to valuation subrings. The
base can have arbitrary characteristic-zero coefficient extensions. -/
namespace MultiplicationBudget.BReflection.FirstRank
open Set QuarterRank
noncomputable section
set_option maxHeartbeats 340000
set_option maxRecDepth 16000
variable {I E : Type} [Field E] [CharZero E]

theorem cut {n : ℕ} [Fintype I] (x : Fin n → E) (y : I → E)
    (hy : AlgebraicIndependent ℚ y) (h : n < Fintype.card I) :
    ∃ V : ValuationSubring E, (∀ c : ℚ, algebraMap ℚ E c ∈ V) ∧
      (∀ i, x i ∈ V) ∧ ∃ j, y j ∉ V := by
  let R := Algebra.adjoin ℚ (range x)
  let B := integralClosure R E
  have ex : ∃ j, y j ∉ B.toSubring := by
    by_contra! hn
    let M := AlgebraicIndependent.matroid ℚ E
    have hi : M.Indep (range y) := AlgebraicIndependent.matroid_indep_iff.mpr
      ((algebraicIndependent_subtype_range hy.injective).mpr hy)
    have hs : range y ⊆ M.closure (range x) := by
      rintro _ ⟨i,rfl⟩
      rw [show M = AlgebraicIndependent.matroid ℚ E from rfl,AlgebraicIndependent.matroid_closure_eq]
      apply (Subalgebra.mem_algebraicClosure _ _).mpr
      exact (show IsIntegral R (y i) from hn i).isAlgebraic
    have ht := M.eRk_mono hs
    rw [M.eRk_closure_eq,hi.eRk_eq_encard,hy.injective.encard_range,ENat.card_eq_coe_fintype_card] at ht
    have hg : Fintype.card I ≤ n := by exact_mod_cast ht.trans (rank_range_le x)
    exact h.not_ge hg
  obtain ⟨j,hj⟩ := ex
  obtain ⟨V,hV,hm⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hj
  have sub : ∀ a ∈ R, a ∈ V := fun a ha => hV (B.algebraMap_mem (⟨a,ha⟩ : R))
  exact ⟨V,fun c => sub _ (R.algebraMap_mem c),
    fun i => sub _ (Algebra.subset_adjoin (mem_range_self i)),j,hm⟩

theorem extended {n : ℕ} {y : Fin n → E} (hy : AlgebraicIndependent ℚ y) :
    AlgebraicIndependent ℚ (Sum.elim (fun _ : Unit => (RatFunc.X : RatFunc E))
      (algebraMap E (RatFunc E) ∘ y)) := by
  apply hy.sumElim_comp
  exact (algebraicIndependent_unique_type_iff (ι:=Unit)).mpr RatFunc.transcendental_X

omit [CharZero E] in
theorem scale_triple (V : ValuationSubring E) (x : Fin 3 → E) (hp : ∃ i, x i ∉ V) :
    ∃ (s : V) (v : Fin 3 → V), IsLocalRing.residue V s = 0 ∧
      (∀ i, (v i : E) = x i * (s : E)) ∧ ∃ j, IsLocalRing.residue V (v j) ≠ 0 := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => V.valuation (x i))
    Finset.univ_nonempty
  have hn : x j ∉ V := by
    obtain ⟨i,hi⟩ := hp
    intro h
    exact hi ((V.valuation_le_one_iff _).mp ((hj i (Finset.mem_univ i)).trans
      ((V.valuation_le_one_iff _).mpr h)))
  have hj0 : x j ≠ 0 := by intro h; exact hn (h ▸ V.zero_mem)
  let s : V := ⟨(x j)⁻¹,(V.mem_or_inv_mem _).resolve_left hn⟩
  have hs : (s : E)*x j = 1 := inv_mul_cancel₀ hj0
  have hres : IsLocalRing.residue V s = 0 := by
    apply (IsLocalRing.residue_eq_zero_iff _).mpr
    rintro ⟨u,hu⟩
    apply hn
    have hun : (↑(u⁻¹ : Vˣ) : E) = x j := by
      apply mul_left_cancel₀ (inv_ne_zero hj0)
      change (s : E) * (↑(u⁻¹ : Vˣ) : E) = (s : E) * x j
      rw [hs,←hu]
      exact congrArg (fun a : V => (a : E)) (Units.mul_inv u)
    exact hun ▸ (↑(u⁻¹ : Vˣ) : V).property
  have hd : ∀ i, ∃ a : V, (a:E) * x j = x i := fun i =>
    (V.valuation_le_iff _ _).mp (hj i (Finset.mem_univ _))
  choose v hv using hd
  have he : ∀ i, (v i : E) = x i * (s : E) := fun i => by
    rw [←hv i,mul_assoc,mul_comm (x j),hs,mul_one]
  refine ⟨s,v,hres,he,j,?_⟩
  have hvj : v j = 1 := Subtype.ext ((he j).trans ((mul_comm _ _).trans hs))
  rw [hvj,map_one]
  exact one_ne_zero

#print axioms cut
#print axioms extended
#print axioms scale_triple
end
end MultiplicationBudget.BReflection.FirstRank
