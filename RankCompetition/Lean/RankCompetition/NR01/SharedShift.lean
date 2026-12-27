module

public import RankCompetition.NR01.SharedCover
public import RankCompetition.NR01.SharedPack

/-!
Both the independent rank obstruction and the attainable family persist uniformly when every tested column moves a little. The radius is independent of the number of strategies and repetitions.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition StructureCompetition.SemiGeometry StructureCompetition.RealProjection Set Topology
open scoped Classical

namespace RankCompetition.NR01.Shared

variable {n j r : ℕ}

variable {A B : Fin n → Fin n → ℝ} {δ : ℝ}

theorem compact_tests (A : Fin n → Fin n → ℝ) (j : ℕ) : IsCompact (tests A j) :=
  (finite_range _).isCompact

theorem tests_ne (A : Fin n → Fin n → ℝ) (j : ℕ) : (tests A j).Nonempty :=
  range_nonempty _

theorem near (h : dist (columns A) (columns B) ≤ δ) (j : ℕ) :
    ∀ x ∈ tests A j, ∃ y ∈ tests B j, dist x y ≤ δ := by
  rintro _ ⟨π,rfl⟩
  have hd := dist_nonneg.trans h
  exact ⟨_,mem_range_self π,(dist_pi_le_iff hd).mpr fun l =>
    (dist_pi_le_iff hd).mp h (π l).2⟩

theorem moved (hn : 3 ≤ n) (hj : 1 ≤ j) (hr : r ≤ prediction n-1)
    (ha : menuValue (slack n) r 2 = 0)
    (h : dist (columns (slack n)) (columns B) ≤ δ) :
    buffer n - δ ≤ W_M (emit n j r) (tests B j) j := by
  have := has_component hn ha j
  have hk := W_perturbation_bound (side n j r) (side n j r) (compact_tests (slack n) j)
    (tests_ne _ _) (compact_tests B j) (tests_ne _ _) (η:=0) (δ:=δ) (near h j)
    (near (by rwa [dist_comm] : dist (columns B) (columns (slack n)) ≤ δ) j)
    (fun a => ⟨a,fun _ _ => le_of_eq (add_zero _).symm⟩)
    (fun a => ⟨a,fun _ _ => le_of_eq (add_zero _).symm⟩) j hj
  rw [zero_add] at hk
  apply sub_le_iff_le_add.mpr
  refine (stable_cost hn hj hr).trans ?_
  rw [add_comm]
  exact sub_le_iff_le_add.mp ((abs_le.mp hk).2)

theorem adaptive_close (hn : 3 ≤ n) (ha : menuValue (slack n) r 2 = 0)
    (h : dist (columns (slack n)) (columns B) ≤ δ) (j : ℕ) :
    W_inf_M (emit n j r) (tests B j) ≤ δ := by
  rw [(adaptive Topology.IsEmbedding.subtypeVal (cont n j r) (diagram n j r) (tests B j)).2]
  refine csSup_le ((tests_ne B j).image _) ?_
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,he⟩ := near (by rwa [dist_comm] :
    dist (columns B) (columns (slack n)) ≤ δ) j x hx
  exact (Metric.infDist_le_dist_of_mem (subset_closure (reachable hn ha hy))).trans he

theorem adaptive_zero (hn : 3 ≤ n) (ha : menuValue (slack n) r 2 = 0) (j : ℕ) :
    W_inf_M (emit n j r) (tests (slack n) j) = 0 := by
  exact le_antisymm (adaptive_close hn ha (by rw [dist_self]) j)
    (W_inf_nonneg _ (compact_tests _ _) (tests_ne _ _))

end RankCompetition.NR01.Shared
