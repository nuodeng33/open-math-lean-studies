import RankCompetition.TR05.JetClusterRange
import RankCompetition.TR05.JetClusterAll

/-!
The full triangle condition on projective dimensions.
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

theorem projective_frontier (hn : ∀ i, 2 ≤ v i) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable v r) (T : Three (univ : Finset (Fin 3)))
    (hx : v T.x ≤ v T.y) (hz : v T.z+1=v T.x+v T.y) :
    InfiniteMean v r ∧ FiniteAngularMean v r := by
  by_cases hs : v T.x ≤ 5
  · exact short_five hn hr hg ⟨_,hs⟩
  have ht := ambient le_rfl hn hr hg
  rw [(MaxAxis.three_dims v T).1,(MaxAxis.three_dims v T).2,
    show 1+((v T.x-1)+(v T.y-1)+(v T.z-1))=v T.x+v T.y+v T.z-2 by omega] at ht
  apply of_clusters hn hr hg T (by omega) ((Nat.le_div_iff_mul_le (by omega)).mpr ht)
  rw [show v T.z=v T.y+v T.x-1 by omega]
  exact Cluster.edge_all (by omega) hx

/-- If each projective dimension is at most the sum of the other two,
both expectations have the claimed behavior at every admissible rank. -/
theorem triangle_projective_three (hn : ∀ i, 2 ≤ v i) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable v r)
    (hw : ∀ j, 2*v j+1 ≤ ∑ i, v i) :
    InfiniteMean v r ∧ FiniteAngularMean v r := by
  obtain ⟨T,hx,hy⟩ := MaxAxis.order v (show (univ : Finset (Fin 3)).card=3 by simp)
  have hsum : (∑ k, v k) = v T.x+v T.y+v T.z := by
    rw [← sum_attach]
    simp [attach_eq_univ,T.all,T.xy,T.xz,T.yz,add_assoc]
  have := hw T.z
  by_cases hz : v T.z+1=v T.x+v T.y
  · exact projective_frontier hn hr hg T hx hz
  apply triangle_three hn hr hg
  intro j
  let u : ↥(univ : Finset (Fin 3)) := ⟨j,mem_univ _⟩
  have h := mem_univ u
  rw [T.all,mem_insert,mem_insert,mem_singleton] at h
  have ht : v u.val ≤ v T.z := by rcases h with h|h|h <;> rw [h] <;> omega
  change v j ≤ v T.z at ht
  omega

end RankCompetition.TR05.Jet
