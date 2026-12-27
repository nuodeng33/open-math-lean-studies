module

public import RankCompetition.NR01.SharedConnected
public import RankCompetition.NR01.SwitchRadius

/-!
A single column permutation challenges the whole menu at once. For each proposed connected strategy, the chosen positions force the same dictionary to approximate the original matrix. Neither dictionary depends on the other, and no entry bound is required.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition StructureCompetition.SemiGeometry StructureCompetition.RealProjection Set Topology
open scoped Classical

namespace RankCompetition.NR01.Shared

variable {n j r : ℕ}

theorem isolate (hn : 3 ≤ n) (hr : r ≤ prediction n - 1)
    (S : Fin j → Set (source n j r)) (hS : ∀ u, IsConnected (S u)) :
    ∃ x ∈ tests (slack n) j, ∀ u, ∀ p ∈ S u, buffer n ≤ dist x (emit n j r p) := by
  choose sel hsel using fun u l => selects (hS u) l
  obtain ⟨b,w,π,hw,hπ⟩ := same_pattern (n:=n) (j:=j) fun l u => sel u l
  refine ⟨batch (slack n) π,mem_range_self π,?_⟩
  intro u p hp
  have hm (i : Fin n) : emit n j r p (w i) = portion p (b u) (w i) := by
    have ht : sel u (w i) = b u := congrFun (hw i) u
    rw [hsel u (w i) p hp,ht]
  refine (unrestricted_error hn ((one_side p (b u) w hm).pad hr)).trans ?_
  refine (dist_pi_le_iff dist_nonneg).mpr fun i => ?_
  have ht := (dist_pi_le_iff dist_nonneg).mp
    (le_refl (dist (batch (slack n) π) (emit n j r p))) (w i)
  change dist (fun z => slack n z (π (w i)).2) (emit n j r p (w i)) ≤ _ at ht
  rw [hπ i] at ht
  exact ht

abbrev Label (n j r : ℕ) := ConnectedComponents (stableCore (emit n j r))

def side (n j r : ℕ) (c : Label n j r) :=
  emit n j r '' stableComponentSet (emit n j r) c

theorem one_permutation (hn : 3 ≤ n) (hr : r ≤ prediction n - 1)
    (T : Finset (Label n j r)) (ht : T.Nonempty) (hc : T.card ≤ j) :
    ∃ x ∈ tests (slack n) j, ∀ u ∈ T, buffer n ≤ strategyErr (side n j r) u x := by
  have : Nonempty ↥T := ht.to_subtype
  have hb : Fintype.card ↥T ≤ j := by simpa using hc
  let e := (Fintype.equivFin ↥T).toEmbedding.trans (Fin.castLEEmb hb)
  let pick (i : Fin j) := (Function.invFun e i).val
  let S i := stableComponentSet (emit n j r) (pick i)
  obtain ⟨x,hx,he⟩ := isolate hn hr S fun _ => isConnected_stableComponentSet _ _
  refine ⟨x,hx,fun u hu => ?_⟩
  rw [strategyErr_eq_infDist_S]
  refine (Metric.le_infDist ((stableComponentSet_nonempty (emit n j r) u).image _)).mpr ?_
  rintro _ ⟨a,ha,rfl⟩
  have hp : pick (e ⟨u,hu⟩) = u := congrArg Subtype.val
    (Function.leftInverse_invFun e.injective ⟨u,hu⟩)
  exact he (e ⟨u,hu⟩) a (by unfold S;rw [hp];exact ha)

theorem stable_cost [Nonempty (Label n j r)] (hn : 3 ≤ n) (hj : 1 ≤ j)
    (hr : r ≤ prediction n-1) :
    buffer n ≤ W_M (emit n j r) (tests (slack n) j) j := by
  let K := tests (slack n) j
  have hk : IsCompact K := (finite_range _).isCompact
  refine le_csInf (W_set_nonempty (side n j r) K hj) ?_
  rintro _ ⟨T,ht,hc,rfl⟩
  obtain ⟨x,hx,he⟩ := one_permutation hn hr T ht hc
  exact (Finset.le_inf' ht (fun u => strategyErr (side n j r) u x) he).trans (menuPointErr_le_menuErr _ hk _ ht hx)

end RankCompetition.NR01.Shared
