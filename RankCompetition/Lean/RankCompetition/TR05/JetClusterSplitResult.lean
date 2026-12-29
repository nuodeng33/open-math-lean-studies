import RankCompetition.TR05.JetClusterEdgeResult
import RankCompetition.TR05.JetClusterSplitScale

/-!
An explicit floor criterion for three-way formats and the first layer beyond the triangle for arbitrarily large short axes.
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

/-- Use the longest factor for the cyclic schedule of split blocks. -/
theorem split_rows (hn : ∀ i, 2 ≤ v i) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable v r) (T : Three (univ : Finset (Fin 3)))
    (hx : v T.x ≤ v T.y) (hy : v T.y ≤ v T.z)
    (ht : Cluster.Split.Enough (v T.x) (v T.y) (v T.z)) :
    InfiniteMean v r ∧ FiniteAngularMean v r := by
  by_cases hs : v T.x ≤ 5
  · exact short_five hn hr hg ⟨_,hs⟩
  by_cases hc : v T.x+v T.y ≤ v T.z+1
  · have hu := ambient le_rfl hn hr hg
    rw [(MaxAxis.three_dims v T).1,(MaxAxis.three_dims v T).2,
      show 1+((v T.x-1)+(v T.y-1)+(v T.z-1))=v T.x+v T.y+v T.z-2 by omega] at hu
    let B := MaxAxis.flip12 (MaxAxis.flip23 T)
    exact of_clusters hn hr hg B hx ((Nat.le_div_iff_mul_le (by omega)).mpr hu)
      (Cluster.Split.realize (a:=v T.x) (by omega) hx hc ht)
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

theorem split_quadratic (hn : ∀ i, 2 ≤ v i) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable v r) (T : Three (univ : Finset (Fin 3)))
    (hx : v T.x ≤ v T.y) (hy : v T.y ≤ v T.z)
    (hs : 20*(v T.x+v T.y+v T.z-2) ≤ v T.x*v T.y)
    (hh : 2*(v T.x+v T.y-3)*(v T.x+v T.y+v T.z-2)^2 ≤ (v T.x*v T.y)^2) :
    InfiniteMean v r ∧ FiniteAngularMean v r :=
  split_rows hn hr hg T hx hy (Cluster.Split.quadratic (by have := hn T.x;omega) hs hh)

/-- If the shortest dimension is at least 80, the triangle condition can
be extended by one, uniformly in both other dimensions. -/
theorem first_layer (hn : ∀ i, 80 ≤ v i) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable v r)
    (hw : ∀ j, 2*v j+1 ≤ ∑ i, v i) : InfiniteMean v r ∧ FiniteAngularMean v r := by
  obtain ⟨T,hx,hy⟩ := MaxAxis.order v (show (univ : Finset (Fin 3)).card=3 by simp)
  have hn' : ∀ i, 2 ≤ v i := fun i => (by have := hn i;omega)
  have hsum : (∑ k, v k) = v T.x+v T.y+v T.z := by
    rw [← sum_attach]
    simp [attach_eq_univ,T.all,T.xy,T.xz,T.yz,add_assoc]
  have := hw T.z
  rcases le_total (6*v T.x) (v T.y) with h|h
  · exact wide_edge hn' hr hg T h hy (by omega)
  exact split_rows hn' hr hg T hx hy (Cluster.Split.middle (hn T.x) hx h (by omega))

end RankCompetition.TR05.Jet
