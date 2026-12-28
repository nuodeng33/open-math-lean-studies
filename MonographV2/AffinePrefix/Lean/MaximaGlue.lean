import MovedForbidden
import CubicThreeRoots
import PositiveOrbit
import AffinePrefixTranslate22Common
namespace StructureCompetition.PrefixFamilies
open Polynomial PencilSelection Set
open scoped Polynomial
noncomputable section

def TableRow (Θ : Set Parameters) (S : Set ℝ) (b c : ℕ) : Prop :=
 movedMaxima Θ S 0 6 ∧ movedMaxima Θ S 1 12 ∧
 IsGreatest {r | (interior (movedImage Θ S 2 r)).Nonempty} b ∧
 IsGreatest {r | domain r ⊆ closure (movedImage Θ S 2 r)} c

theorem moved_scale_mono {Θ : Set Parameters} {S T : Set ℝ} {j r : ℕ} (h : S ⊆ T) :
 movedImage Θ S j r ⊆ movedImage Θ T j r := by
 rintro _ ⟨p,d,n,⟨a,am,ha,q,hq⟩,v⟩
 exact ⟨p,d,n,⟨a,h am,ha,q,hq⟩,v⟩

theorem translate22_exact_domain {Θ : Set Parameters} {S : Set ℝ}
 (hn : Θ.Nonempty) (one : (1:ℝ)∈S) : domain 22 ⊆ movedImage Θ S 2 22 :=
 moved_cover hn one translate22_all

theorem high_table {Θ : Set Parameters} {S : Set ℝ} (hn : Θ.Nonempty) (one : (1:ℝ)∈S)
 (op : (interior (movedImage Θ S 2 24)).Nonempty)
 (de : domain 24 ⊆ closure (movedImage Θ S 2 24)) :
 TableRow Θ S 24 24 := by
 obtain ⟨d0,d1⟩:=affine_first hn one
 refine ⟨d0,d1,⟨op,?_⟩,⟨de,?_⟩⟩
 · intro r h;exact moved_bound (h.mono interior_subset)
 · intro r h;exact moved_bound (closure_nonempty_iff.mp ((domain_nonempty r).mono h))

theorem low_table {Θ : Set Parameters} {S : Set ℝ} (hn : Θ.Nonempty) (one : (1:ℝ)∈S)
 (op : (interior (movedImage Θ S 2 24)).Nonempty)
 (miss : ¬domain 24 ⊆ closure (movedImage Θ S 2 24)) :
 TableRow Θ S 24 22 := by
 obtain ⟨d0,d1⟩:=affine_first hn one
 refine ⟨d0,d1,⟨op,?_⟩,⟨(translate22_exact_domain hn one).trans subset_closure,?_⟩⟩
 · intro r h;exact moved_bound (h.mono interior_subset)
 · intro r h
   have nz := closure_nonempty_iff.mp ((domain_nonempty r).mono h)
   have b := moved_bound nz
   have ne := (moved_forbidden nz).2
   have nt : r≠24 := by rintro rfl;exact miss h
   omega

theorem positive_scale_table {Θ : Set Parameters} (θ : Parameters) (hθ : θ∈Θ)
 (op : (interior (movedImage Θ {1} 2 24)).Nonempty)
 (he : ThreeRoots (sexticCubic θ)) {S : Set ℝ} (all : Ioi (0:ℝ) ⊆ S) :
 TableRow Θ S 24 24 := by
 have one : (1:ℝ)∈S := all (show (1:ℝ)∈Ioi (0:ℝ) from (zero_lt_one : (0:ℝ)<1))
 have mono : ({1}:Set ℝ) ⊆ S := singleton_subset_iff.mpr one
 exact high_table ⟨θ,hθ⟩ one (op.mono (interior_mono (moved_scale_mono mono)))
   ((positive_scale_dense24 θ hθ (sub_pos.mp ((three_distinct_iff_disc θ).mp he))).trans
    (closure_mono (moved_scale_mono all)))
#print axioms positive_scale_table
#print axioms low_table
end
end StructureCompetition.PrefixFamilies
