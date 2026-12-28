module

public import StructureCompetition.IsolatedGaps.Saturation
public import StructureCompetition.PencilSelection.ThinPolynomial

/-! From field charges to a null algebraic exceptional set, including the closure. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module RealProjection MeasureTheory Set Topology
open scoped Polynomial
noncomputable section

abbrev RelationAt (d : ℕ) := MvPolynomial (Fin (d+1)) ℚ

lemma relations_countable (d : ℕ) : Countable (RelationAt d) := by
  apply Function.Surjective.countable
    (f := AddMonoidAlgebra.ofCoeff (R := ℚ) (M := Fin (d+1) →₀ ℕ))
  rintro ⟨p⟩
  exact ⟨p,rfl⟩

variable {d : ℕ}

lemma relation_rows (p : RelationAt d) :
    IsPoly (fun x : VectorAt d => MvPolynomial.aeval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C]
    exact .const _
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,MvPolynomial.aeval_X]
    exact hp.mul (PMap.proj i).scalar

lemma relation_witness {p : RelationAt d} (hp : p ≠ 0) :
    ∃ x : VectorAt d, MvPolynomial.aeval x p ≠ 0 := by
  by_contra! h
  apply hp
  apply MvPolynomial.map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective
  apply MvPolynomial.funext
  intro x
  rw [MvPolynomial.eval_map,← MvPolynomial.aeval_def,h,map_zero,map_zero]

theorem independent_vectors (d : ℕ) :
    ∀ᵐ x ∂(volume : Measure (VectorAt d)), AlgebraicIndependent ℚ x := by
  let := relations_countable d
  have he : ∀ᵐ x ∂(volume : Measure (VectorAt d)),
      ∀ p : RelationAt d, MvPolynomial.aeval x p = 0 → p = 0 := by
    rw [ae_all_iff]
    intro p
    by_cases hp : p = 0
    · exact ae_of_all _ (fun _ _ => hp)
    obtain ⟨x,hx⟩ := relation_witness hp
    exact (polynomial_ae_ne volume (relation_rows p) hx).mono (fun _ h₁ h₂ => (h₁ h₂).elim)
  exact he.mono fun _ h => algebraicIndependent_iff.mpr h

def Thin (S : Set (VectorAt d)) :=
  ∃ f : VectorAt d → ℝ, IsPoly f ∧ (∀ᵐ x ∂volume, f x ≠ 0) ∧ ∀ x ∈ closure S, f x = 0

theorem thin_of_dependent {S : Set (VectorAt d)} (hs : Semi (fun x => x ∈ S))
    (hd : ∀ x ∈ S, ¬ AlgebraicIndependent ℚ x) : Thin S := by
  refine thin_zero volume hs (Set.eq_empty_of_forall_notMem ?_)
  intro x hx
  obtain ⟨y,hy,hm⟩ := ((mem_closure_iff_frequently.mp
    (Measure.dense_of_ae (independent_vectors d) x)).and_eventually
      (isOpen_interior.mem_nhds hx)).exists
  exact hd y (interior_subset hm) hy

lemma Thin.null {S : Set (VectorAt d)} (h : Thin S) : volume (closure S) = 0 := by
  obtain ⟨_,_,ha,he⟩ := h
  apply measure_mono_null _ (ae_iff.mp ha)
  intro x hx hn
  exact hn (he _ hx)

lemma Thin.empty {S : Set (VectorAt d)} (h : Thin S) : interior (closure S) = ∅ := by
  obtain ⟨_,_,ha,he⟩ := h
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨y,hy,hm⟩ := ((mem_closure_iff_frequently.mp (Measure.dense_of_ae ha x)).and_eventually
    (isOpen_interior.mem_nhds hx)).exists
  exact hy (he _ (interior_subset hm))

theorem unrestricted_thin : Thin (saturate 56 (After .six 2)) := by
  apply thin_of_dependent (semi_after ..)
  rintro _ ⟨p,⟨V,hv,W,hw,hp⟩,hd,_,a,b,_,rfl⟩
  exact two_dependent hv hw hp hd a b

end

end StructureCompetition.IsolatedGaps
