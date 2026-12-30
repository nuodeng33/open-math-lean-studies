import PunctualPair
import PunctualGram

/-! From rank-one pairing data on an orbit subspace to a vanishing relation
in the ambient vector space. All hypotheses about geometric monodromy,
the comparison of local pairings, and the geometric lift are external. -/

namespace Punctual

open scoped Matrix

variable {F U : Type*} [Field F] [AddCommGroup U] [Module F U]

theorem rank_one_of_line {D : Module.End F U} {v : U}
    (h : ∀ x, ∃ a : F, a • v = D x) :
    Module.finrank F (LinearMap.range D) ≤ 1 := by
  have le : LinearMap.range D ≤ Submodule.span F {v} := by
    intro y hy
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
    exact Submodule.mem_span_singleton.mpr (h x)
  apply (Submodule.finrank_mono le).trans
  apply finrank_le_one_iff.mpr
  refine ⟨⟨v, Submodule.subset_span (Set.mem_singleton v)⟩, ?_⟩
  intro y
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp y.property
  exact ⟨a, Subtype.ext ha⟩

theorem interior_trivial [FiniteDimensional F U] {A B S : Module.End F U} {v : U}
    (ha : IsNilpotent (A - 1)) (hb : IsNilpotent (B - 1))
    (hs : SemisimplePair A B) (hp : A * S = B)
    (h : ∀ x, ∃ a : F, a • v = (S - 1) x) : S = 1 := by
  have hr : Module.finrank F (LinearMap.range (B - A)) ≤ 1 := by
    apply rank_one_of_line (v := A v)
    intro x
    obtain ⟨a, ha'⟩ := h x
    refine ⟨a, ?_⟩
    rw [← A.map_smul, ha', LinearMap.sub_apply, one_apply_eq_self, map_sub,
      LinearMap.sub_apply, ← hp, mul_apply_eq_comp]
  obtain ⟨hA, hB⟩ := unipotent_pair_trivial ha hb hr hs
  rwa [hA, one_mul, hB] at hp

variable {I L : Type*} [Fintype I] [Fintype L]

/-- The last pairing vector has the same direction as the prescribed
coefficient vector on the entire orbit. The columns need not be independent. -/
theorem line_from_pairings {M : Matrix I L F} {J : Matrix I I F}
    {T : Module.End F (I → F)} {c : F}
    {i : U →ₗ[F] (I → F)} {S : Module.End F U} {v : U} {d : L → F}
    (hi : Function.Injective i) (ht : ∀ x, T (i x) = i (S x))
    (hv : M.mulVecLin d = i v) (hT : T - 1 = c • (M * Mᵀ * J).mulVecLin)
    (hP : ∀ x, ∃ b : F, (Mᵀ * J).mulVecLin (i x) = b • d) :
    ∀ x, ∃ a : F, a • v = (S - 1) x := by
  intro x
  obtain ⟨b, hb⟩ := hP x
  refine ⟨c * b, hi ?_⟩
  rw [map_smul, LinearMap.sub_apply, one_apply_eq_self, map_sub, ← ht]
  change (c * b) • i v = (T - 1) (i x)
  rw [hT, LinearMap.smul_apply, Matrix.mul_assoc, Matrix.mulVecLin_mul,
    LinearMap.comp_apply, hb, map_smul, hv, mul_smul]

/-- Integrated linear-algebra conclusion. The pair acts on U and T on
the ambient space. L indexes all local columns at the distinguished value,
including any repeated-letter words. C is an invariant complement to i(U).
Only the equality M d = 0 is asserted here. -/
theorem vanishing_relation [FiniteDimensional F U] [LinearOrder F] [IsStrictOrderedRing F]
    {M : Matrix I L F} {J : Matrix I I F}
    {T : Module.End F (I → F)} {c : F}
    {A B S : Module.End F U} {i : U →ₗ[F] (I → F)}
    {C : Submodule F (I → F)} {v : U} {d : L → F}
    (ha : IsNilpotent (A - 1)) (hb : IsNilpotent (B - 1))
    (hs : SemisimplePair A B) (hp : A * S = B)
    (hi : Function.Injective i) (ht : ∀ x, T (i x) = i (S x))
    (hC : IsCompl (LinearMap.range i) C) (hTC : Stable T C)
    (hJ : Function.Surjective J.mulVecLin) (hc : c ≠ 0)
    (hT : T - 1 = c • (M * Mᵀ * J).mulVecLin)
    (hv : M.mulVecLin d = i v)
    (hP : ∀ x, ∃ b : F, (Mᵀ * J).mulVecLin (i x) = b • d) :
    M.mulVecLin d = 0 := by
  have hS := interior_trivial ha hb hs hp (line_from_pairings hi ht hv hT hP)
  have hf : ∀ y ∈ LinearMap.range i, T y = y := by
    intro y hy
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
    rw [ht, hS, one_apply_eq_self]
  have hd := fixed_disjoint_range hC hTC hf
  rw [transvection_range hJ hc hT] at hd
  exact Submodule.disjoint_def.mp hd _ (LinearMap.mem_range.mpr ⟨v, hv.symm⟩)
    (M.mulVecLin.mem_range_self d)

end Punctual
