import Special20Rows
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
namespace MF25.ChapterSix.Special20
open Polynomial StructureCompetition.PencilSelection
open scoped IntermediateField.algebraAdjoinAdjoin Polynomial
noncomputable section
abbrev M := AlgebraicIndependent.matroid ℚ ℝ
theorem in_closure {s : Finset ℝ} {x : ℝ} (hx : x ∈ scalars s) :
    x ∈ M.closure (s : Set ℝ) := by
  rw [AlgebraicIndependent.matroid_closure_eq]
  exact (Subalgebra.mem_algebraicClosure _ _).mpr (scalar_algebraic hx)
theorem quadratic_closes {s : Finset ℝ} {x y:ℝ} (hs : x+y∈scalars s) (hp : x*y∈scalars s) :
    x ∈ M.closure (s:Set ℝ) := by
  let F:=scalars s
  let a:F:=⟨x+y,hs⟩
  let b:F:=⟨x*y,hp⟩
  have h : IsAlgebraic F x := by
    refine ⟨X^2 - C a*X+C b, ?_, ?_⟩
    · intro he
      have hh:=congrArg (fun f:F[X]=>f.coeff 2) he
      simp [coeff_X_pow] at hh
    · simp only [map_add,map_sub,map_mul,map_pow,aeval_X,aeval_C]
      change x^2-(x+y)*x+x*y=0
      ring
  rw [AlgebraicIndependent.matroid_closure_eq]
  exact (Subalgebra.mem_algebraicClosure _ _).mpr (h.restrictScalars (Algebra.adjoin ℚ (s:Set ℝ)))
theorem book {small big t:Finset ℝ} (hc : (big:Set ℝ) ⊆ M.closure (small:Set ℝ)) (h : big ⊆ t) :
    ∃ s:Finset ℝ, (t:Set ℝ) ⊆ M.closure (s:Set ℝ) ∧ s.card ≤ small.card + (t.card-big.card) := by
  let s:=small ∪ (t \ big)
  have hi : small⊆s := Finset.subset_union_left
  refine ⟨s,?_,?_⟩
  · intro x hx
    by_cases hb : x∈big
    · exact M.closure_subset_closure (show (small:Set ℝ)⊆s from hi) (hc hb)
    exact in_closure (scalar_recorded (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,hb⟩)))
  exact (Finset.card_union_le ..).trans (by rw [Finset.card_sdiff_of_subset h])
theorem independent_cost {small big:Finset ℝ} {p:ℝ[X]} {n:ℕ}
    (hc:(big:Set ℝ)⊆M.closure (small:Set ℝ)) (hf:Known big p)
    (hi:AlgebraicIndependent ℚ (fun j:Fin n=>p.coeff j.val)) : n ≤ small.card := by
  let v (j:Fin n):=p.coeff j.val
  have hv : M.Indep (Set.range v) := AlgebraicIndependent.matroid_indep_iff.mpr
    ((algebraicIndependent_subtype_range hi.injective).mpr hi)
  have he : Set.range v ⊆ M.closure (small:Set ℝ) := by
    rintro _ ⟨j,rfl⟩
    exact M.closure_subset_closure_of_subset_closure hc (in_closure (hf j.val))
  have hd := M.eRk_mono he
  rw [M.eRk_closure_eq,hv.eRk_eq_encard,hi.injective.encard_range,
    ENat.card_eq_coe_fintype_card,Fintype.card_fin] at hd
  have hb := hd.trans (M.eRk_le_encard _)
  rw [Set.encard_coe_eq_coe_finsetCard] at hb
  exact_mod_cast hb
#print axioms quadratic_closes
#print axioms independent_cost
end
end MF25.ChapterSix.Special20
