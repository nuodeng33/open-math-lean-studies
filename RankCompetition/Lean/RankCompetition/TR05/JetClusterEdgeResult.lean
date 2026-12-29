import RankCompetition.TR05.JetClusterEdgeWide
import RankCompetition.TR05.JetClusterAll

/-!
The layer one unit beyond the triangle condition, with no upper bound on the shortest dimension.
-/

set_option autoImplicit false
noncomputable section
open Module Finset NLA.Statements.TR06 NLA.TR06.Segre
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open scoped Classical

namespace RankCompetition.TR05.Jet
open Plane Replicate
variable {d r : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}

variable {v : Fin 3 → ℕ}

/-- Rank conclusion when the middle side is at least six times the shortest
and the longest side is at most the sum of the other sides minus one. -/
theorem wide_edge (hn : ∀ i, 2 ≤ v i) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable v r) (T : Three (univ : Finset (Fin 3)))
    (hw : 6*v T.x ≤ v T.y) (hy : v T.y ≤ v T.z) (hz : v T.z+1 ≤ v T.y+v T.x) :
    InfiniteMean v r ∧ FiniteAngularMean v r := by
  by_cases hs : v T.x ≤ 5
  · exact short_five hn hr hg ⟨_,hs⟩
  rcases hz.eq_or_lt with he|he
  · have hu := ambient le_rfl hn hr hg
    rw [(MaxAxis.three_dims v T).1,(MaxAxis.three_dims v T).2,
      show 1+((v T.x-1)+(v T.y-1)+(v T.z-1))=v T.y+v T.z+(v T.x-2) by omega] at hu
    apply of_clusters hn hr hg T hy ((Nat.le_div_iff_mul_le (by omega)).mpr hu)
    rw [show v T.z = v T.y+(v T.x-1) by omega]
    exact Cluster.edge_wide (by omega) hw rfl
  apply triangle_three hn hr hg
  intro j
  have hu : v j ≤ v T.z := by
    let u : ↥(univ : Finset (Fin 3)) := ⟨j,mem_univ _⟩
    have h := mem_univ u
    rw [T.all,mem_insert,mem_insert,mem_singleton] at h
    change v u.val ≤ v T.z
    rcases h with h|h|h <;> rw [h] <;> omega
  have hsum : (∑ k, v k) = v T.x+v T.y+v T.z := by
    rw [← sum_attach]
    simp [attach_eq_univ,T.all,T.xy,T.xz,T.yz,add_assoc]
  omega

end RankCompetition.TR05.Jet
