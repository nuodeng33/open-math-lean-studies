import PositiveFinal
import AffinePrefixOpenMiss24
namespace StructureCompetition.PrefixFamilies
open Set PencilSelection
noncomputable section

/-- The translate row applies even to an arbitrary infinite menu with only an
upper bound on A=v+5u²/8; no bound on w is needed. -/
theorem translated_row_of_bddA {Θ : Set Parameters} (hn : Θ.Nonempty)
    (bd : BddAbove (depressedA '' Θ)) : TableRow Θ {1} 24 22 := by
 obtain ⟨θ,hθ⟩:=hn
 obtain ⟨K,bd⟩:=bd
 have one : (1:ℝ)∈({1}:Set ℝ) := by simp
 apply low_table ⟨θ,hθ⟩ one (translate24_physical_open θ hθ)
 apply bounded_translate_not_dense24 (K:=max K 0) (le_max_right ..)
 intro s hs
 exact (bd (mem_image_of_mem _ hs)).trans (le_max_left ..)

/-- Concrete boundedness in the original θ-coordinates; accommodates arbitrary
nonempty bounded lists, not just finite lists. -/
theorem translated_original_row {Θ : Set Parameters} (hn : Θ.Nonempty)
    (hb : ∃ K : ℝ, ∀ θ ∈ Θ, |θ.u|≤K ∧ |θ.v|≤K ∧ |θ.w|≤K) : TableRow Θ {1} 24 22 := by
 apply translated_row_of_bddA hn
 obtain ⟨K,hb⟩:=hb
 refine ⟨K+5*K^2/8,?_⟩
 rintro _ ⟨θ,hθ,rfl⟩
 obtain ⟨hu,hv,_⟩:=hb θ hθ
 have sq : θ.u^2≤K^2 := by
   rw [←sq_abs θ.u]
   exact pow_le_pow_left₀ (abs_nonneg _) hu 2
 unfold depressedA
 have := (le_abs_self θ.v).trans hv
 nlinarith

theorem translated_finite_row {Θ : Set Parameters} (hn : Θ.Nonempty) (hf : Θ.Finite) :
    TableRow Θ {1} 24 22 :=
  translated_row_of_bddA hn (hf.image depressedA).bddAbove

/-- Repeated roots are included on the excluded side. No cardinality or coefficient
bound on the original menu, and all nonzero input scales are allowed. -/
theorem no_three_original_row {Θ : Set Parameters} (hn : Θ.Nonempty)
    (h : ¬ ∃ θ∈Θ, ThreeRoots (sexticCubic θ)) : TableRow Θ univ 24 22 := by
 obtain ⟨θ,hθ⟩:=hn
 have i : ({1}:Set ℝ) ⊆ univ := subset_univ _
 apply low_table ⟨θ,hθ⟩ (mem_univ _) ((translate24_physical_open θ hθ).mono (interior_mono (moved_scale_mono i)))
 apply nonpositive_affine_not_dense24
 intro s hs
 exact le_of_not_gt (fun pos=>h ⟨s,hs,(three_distinct_iff_disc s).mpr pos⟩)

/-- Exactly the two affine rows in the paper, in its original real-cubic language. -/
theorem arbitrary_affine_table {Θ : Set Parameters} (hn : Θ.Nonempty) :
   ((∃ θ∈Θ, ThreeRoots (sexticCubic θ)) → TableRow Θ univ 24 24) ∧
   ((¬ ∃ θ∈Θ, ThreeRoots (sexticCubic θ)) → TableRow Θ univ 24 22) :=
 ⟨fun h=>positive_original_row h (subset_univ _),no_three_original_row hn⟩
#print axioms translated_original_row
#print axioms translated_finite_row
#print axioms arbitrary_affine_table
end
end StructureCompetition.PrefixFamilies
