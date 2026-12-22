module

public import StructureCompetition.Symmetric.LineSquare
public import StructureCompetition.Symmetric.RawSpare

/-!
# Retained lines at and above the square budget

With a connected dense robust locus already at the square budget, every
extra slot can be varied freely over that dense subset. This extends
the one-strategy conclusion to all larger budgets.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Elementwise Topology
open Filter Matrix

namespace StructureCompetition.RankOneAtom

open HermMat

variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}

theorem lineInput_locallyPathConnected : LocallyPathConnectedSpace (LineInput 𝕜 n m) := by
  have : LocallyPathConnectedSpace (StoredVector 𝕜 n) := isOpen_ne.locallyPathConnectedSpace
  exact (storeLines_open.isQuotientMap continuous_storeLines
    storeLines_surjective).locallyPathConnectedSpace

theorem lineSlot_pathConnected (hn : 0 < n) :
    IsPathConnected (Set.univ : Set (LineSlot 𝕜 n)) := by
  rw [← Set.univ_prod_univ]
  exact isPathConnected_univ.prod (line_pathConnected hn)

/-- Add a free slot, leaving the robust tail unchanged. -/
def linePrepend (p : LineSlot 𝕜 n × LineInput 𝕜 n m) : LineInput 𝕜 n (m+1) :=
  Fin.cons p.1 p.2

lemma continuous_linePrepend :
    Continuous (linePrepend (𝕜 := 𝕜) (n := n) (m := m)) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => exact continuous_fst
  | succ j => exact (continuous_apply j).comp continuous_snd

theorem linePrepend_robust (hn : 0 < n) (hm : n ≤ m) (a : LineSlot 𝕜 n)
    {x : LineInput 𝕜 n m} (hx : x ∈ robustLocus lineMap) :
    linePrepend (a,x) ∈ robustLocus lineMap := by
  obtain ⟨u,rfl⟩ := storeLine_surjective a
  obtain ⟨P,rfl⟩ := storeLines_surjective x
  let Q : StoredRaw 𝕜 n (m+1) := Fin.cons u P
  have h₁ : linePrepend (storeLine u,storeLines P) = storeLines Q := by
    funext i
    cases i using Fin.cases <;> rfl
  have h₂ : storedRawVal Q = rawPrepend (u.1,u.2.1) (storedRawVal P) := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [h₁,storeLines_robust_iff hn,h₂]
  exact rawPrepend_robust hm _ ((storeLines_robust_iff hn _).mp hx)

theorem line_connected_dense (hn : 0 < n) (hm : n ≤ m) :
    IsConnected (robustLocus (lineMap (𝕜 := 𝕜) (n := n) (m := m))) ∧
    Dense (robustLocus (lineMap (𝕜 := 𝕜) (n := n) (m := m))) := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨(line_square_pathConnected hn).isConnected,line_square_dense hn⟩
  | succ k hk ih =>
    obtain ⟨hc,hd⟩ := ih
    let S := (Set.univ : Set (LineSlot 𝕜 n)) ×ˢ
      robustLocus (lineMap (𝕜 := 𝕜) (n := n) (m := k))
    have hS : IsConnected (linePrepend '' S) :=
      ((lineSlot_pathConnected hn).isConnected.prod hc).image _ continuous_linePrepend.continuousOn
    have hD : Dense (linePrepend '' S) :=
      (Fin.consEquiv (fun _ => LineSlot 𝕜 n) (n := k)).surjective.denseRange.dense_image
        continuous_linePrepend (dense_univ.prod hd)
    have hs : linePrepend '' S ⊆ robustLocus lineMap := by
      rintro _ ⟨⟨a,x⟩,hx,rfl⟩
      exact linePrepend_robust hn hk a hx.2
    exact ⟨hS.subset_closure hs (fun z _ => hD z),hD.mono hs⟩

theorem line_pathConnected_robust (hn : 0 < n) (hm : n ≤ m) :
    IsPathConnected (robustLocus (lineMap (𝕜 := 𝕜) (n := n) (m := m))) := by
  have : LocallyPathConnectedSpace (LineInput 𝕜 n m) := lineInput_locallyPathConnected
  exact (isOpen_robustLocus lineMap).isConnected_iff_isPathConnected.mp
    (line_connected_dense hn hm).1

theorem line_full_output (hn : 0 < n) (hm : n ≤ m)
    (c : ConnectedComponents (robustLocus (lineMap (𝕜 := 𝕜) (n := n) (m := m)))) :
    lineOutputs 𝕜 n m c = Set.univ := by
  obtain ⟨hc,hd⟩ := line_connected_dense (𝕜 := 𝕜) hn hm
  let inst := isPreconnected_iff_preconnectedSpace.mp hc.isPreconnected
  have he : componentSet lineMap c = robustLocus (lineMap (𝕜 := 𝕜) (n := n) (m := m)) :=
    Set.Subset.antisymm (componentSet_subset_robustLocus _ _) fun _ hx =>
      ⟨hx,Subsingleton.elim _ _⟩
  rw [lineOutputs,he]
  refine Set.eq_univ_of_forall fun Y => ?_
  obtain ⟨x,rfl⟩ : Y ∈ Set.range (lineMap (m := m)) := by
    rw [lineMap_range hn, rankLocus_univ hm]; trivial
  exact image_closure_subset_closure_image continuous_lineMap ⟨x,hd x,rfl⟩

theorem line_all_menus (hn : 0 < n) (hm : n ≤ m) (N : RealNorm (HermMat 𝕜 n)) :
    WithNorm.W_inf_norm N (lineOutputs 𝕜 n m) = 0 ∧
      ∀ j ≥ 1, WithNorm.W_norm N (lineOutputs 𝕜 n m) j = 0 := by
  obtain ⟨x,hx⟩ := (line_connected_dense (𝕜 := 𝕜) hn hm).1.nonempty
  exact errors_of_full_output N ⟨ConnectedComponents.mk ⟨x,hx⟩,line_full_output hn hm _⟩


end StructureCompetition.RankOneAtom
