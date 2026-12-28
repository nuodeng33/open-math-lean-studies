import AffineRowsFinal
import Prefix22Profile
namespace StructureCompetition.PrefixFamilies
open Set PencilSelection
noncomputable section
/-- Both directions for the actual original cubic, including arbitrary infinite menus.
The empty menu is allowed by this density equivalence. -/
theorem affine_dense_iff_three (Θ : Set Parameters) :
 (domain 24 ⊆ closure (movedImage Θ univ 2 24)) ↔ ∃ θ∈Θ, ThreeRoots (sexticCubic θ) := by
 constructor
 · intro hd
   by_contra h
   apply (nonpositive_affine_not_dense24 (Θ:=Θ) _) hd
   intro θ hθ
   exact le_of_not_gt (fun pos=>h ⟨θ,hθ,(three_distinct_iff_disc θ).mpr pos⟩)
 · rintro ⟨θ,hθ,s⟩
   exact (positive_scale_dense24 θ hθ (sub_pos.mp ((three_distinct_iff_disc θ).mp s))).trans
     (closure_mono (moved_scale_mono (subset_univ _)))

/-- The four rows of AFFINE-PREFIX §1, with EXACT maximal output degrees (not
a set of degrees presumed to be contiguous). Fixed scale 1 permits translation,
not a replacement for the first row where the space is held entirely fixed. -/
theorem published_four_rows {Θ : Set Parameters} (hf : Θ.Finite) (hn : Θ.Nonempty) :
 ((IsGreatest {r | hasOpen Θ 0 r} 2 ∧ IsGreatest {r | hasDense Θ 0 r} 2) ∧
  (IsGreatest {r | hasOpen Θ 1 r} 12 ∧ IsGreatest {r | hasDense Θ 1 r} 12) ∧
  (IsGreatest {r | hasOpen Θ 2 r} 22 ∧ IsGreatest {r | hasDense Θ 2 r} 20)) ∧
 TableRow Θ {1} 24 22 ∧
 ((¬ ∃ θ∈Θ, ThreeRoots (sexticCubic θ)) → TableRow Θ univ 24 22) ∧
 ((∃ θ∈Θ, ThreeRoots (sexticCubic θ)) → TableRow Θ univ 24 24) :=
 ⟨MF25.Prefix22.finite_profile hf hn,translated_finite_row hn hf,
 (arbitrary_affine_table hn).2,(arbitrary_affine_table hn).1⟩

theorem original_two_examples :
 ThreeRoots (sexticCubic ⟨0,1,0⟩) ∧ ¬ ThreeRoots (sexticCubic ⟨0,-1,0⟩) := by
 rw [three_distinct_iff_disc,three_distinct_iff_disc]
 norm_num [depressedA,depressedB]
#print axioms published_four_rows
#print axioms affine_dense_iff_three
#print axioms original_two_examples
end
end StructureCompetition.PrefixFamilies
