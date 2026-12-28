module

public import StructureCompetition.Symmetric.SupportLift

@[expose] public section
open scoped Matrix Matrix.Norms.Elementwise Topology
open Filter
namespace StructureCompetition.RankOneAtom
open HermMat
variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}




/-- Exact support is preserved under a common scalar, including zero. -/
lemma smul_exactSupport {A : Fin m → RankOneAtom 𝕜 n} (ha : A ∈ exactSupport 𝕜 n m) (t : ℝ) :
    (fun i => smulAtom t (A i)) ∈ exactSupport 𝕜 n m := by
  classical
  by_cases ht : t = 0
  · have he : (fun i => smulAtom t (A i)) = fun _ => 0 := by
      funext i; apply Subtype.ext; simp [smulAtom, ht]
    rw [he]; exact exactSupport_zero
  let B := fun i => smulAtom t (A i)
  have hcount : supportCount B = supportCount A := by
    unfold supportCount
    congr 1
    apply Finset.filter_congr
    intro i _
    exact ⟨fun h hi => h (Subtype.ext (by simp [B, smulAtom, hi])), fun h => smulAtom_nonzero h ht⟩
  have he : effMap 𝕜 n m A = t⁻¹ • effMap 𝕜 n m B := by
    unfold effMap
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => (inv_smul_smul₀ ht (A i).val).symm
  change (effMap 𝕜 n m B).1.rank = supportCount B
  change (effMap 𝕜 n m A).1.rank = supportCount A at ha
  refine le_antisymm (rank_le_support _) ?_
  rw [hcount, ← ha, he]
  exact rank_smul_le _ _

theorem exactSupport_contractible (𝕜 : Type*) [RCLike 𝕜] (n m : ℕ) :
    ContractibleSpace (exactSupport 𝕜 n m) := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨⟨_, exactSupport_zero⟩, ⟨{
    toFun := fun p => ⟨_, smul_exactSupport p.2.2 (1 - (p.1 : ℝ))⟩
    continuous_toFun := (continuous_pi fun i => continuous_smulAtom.comp
      ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).prodMk
        ((continuous_apply i).comp (continuous_subtypeVal.comp continuous_snd)))).subtype_mk _
    map_zero_left := ?_
    map_one_left := ?_
  }⟩⟩
  · intro x; apply Subtype.ext; funext i; apply Subtype.ext; simp [smulAtom]
  · intro x; apply Subtype.ext; funext i; apply Subtype.ext; simp [smulAtom]

theorem stableCore_contractible (𝕜 : Type*) [RCLike 𝕜] (hm : m ≤ n) :
    ContractibleSpace (stableCore (effMap 𝕜 n m)) := by
  rw [stableCore_eq_exactSupport hm]
  exact exactSupport_contractible _ _ _

/-- For overcomplete budgets the dense connected robust locus already
forces connectedness, without any assertion about the support formula. -/
theorem stableCore_connected (𝕜 : Type*) [RCLike 𝕜] (hn : 2 ≤ n) (m : ℕ) :
    IsConnected (stableCore (effMap 𝕜 n m)) := by
  by_cases h : m ≤ n
  · let inst := stableCore_contractible 𝕜 h
    exact isConnected_iff_connectedSpace.mpr inferInstance
  · obtain ⟨hc, hd⟩ := spare_connected_dense (𝕜 := 𝕜) hn (lt_of_not_ge h)
    exact hc.subset_closure (robustLocus_subset_stableCore _) fun x _ => hd x

lemma stableCore_component (𝕜 : Type*) [RCLike 𝕜] (hn : 2 ≤ n) (m : ℕ) :
    Nonempty (ConnectedComponents (stableCore (effMap 𝕜 n m))) ∧
      Subsingleton (ConnectedComponents (stableCore (effMap 𝕜 n m))) := by
  let inst := isConnected_iff_connectedSpace.mp (stableCore_connected 𝕜 hn m)
  exact ⟨inferInstance, inferInstance⟩

lemma stableCore_unique_set (hn : 2 ≤ n)
    (c : ConnectedComponents (stableCore (effMap 𝕜 n m))) :
    stableComponentSet (effMap 𝕜 n m) c = stableCore (effMap 𝕜 n m) := by
  let inst := (stableCore_component 𝕜 hn m).2
  exact Set.Subset.antisymm (stableComponentSet_subset_stableCore _ _) fun A ha =>
    ⟨⟨A,ha⟩, Subsingleton.elim _ _,rfl⟩

lemma stableCore_closed_image (hn : 2 ≤ n) :
    closure (effMap 𝕜 n m '' stableCore (effMap 𝕜 n m)) = rankLocus 𝕜 n m := by
  by_cases h : m ≤ n
  · rw [stableCore_image h, (isClosed_rankLocus m).closure_eq]
  have hu := (theorem1_spare (𝕜 := 𝕜) hn (lt_of_not_ge h)).2
  refine (Set.eq_univ_of_forall ?_).trans (rankLocus_univ (by omega)).symm
  · intro x
    exact closure_mono (Set.image_mono (robustLocus_subset_stableCore (effMap 𝕜 n m)))
      (show x ∈ closure (effMap 𝕜 n m '' robustLocus (effMap 𝕜 n m)) by rw [hu]; trivial)

/-- The stable policy has the adaptive error for every positive menu size,
for arbitrary test sets and all three budget regimes. -/
theorem stable_menu_eq_adaptive (hn : 2 ≤ n) (K : Set (HermMat 𝕜 n)) (j : ℕ) (hj : 1 ≤ j) :
    W_M (effMap 𝕜 n m) K j = W_inf_target (effMap 𝕜 n m) K := by
  let inst := (stableCore_component 𝕜 hn m).1
  let S := fun c => effMap 𝕜 n m '' stableComponentSet (effMap 𝕜 n m) c
  have he : ∀ c, S c = effMap 𝕜 n m '' stableCore (effMap 𝕜 n m) :=
    fun c => congrArg (Set.image _) (stableCore_unique_set hn c)
  change W S K j = _
  rw [identical_menu_errors S _ K he j hj]
  have hh : globalClosure S = closure (Set.range (effMap 𝕜 n m)) := by
    unfold globalClosure
    rw [show (⋃ c, S c) = effMap 𝕜 n m '' stableCore (effMap 𝕜 n m) from
      (congrArg Set.iUnion (funext he)).trans (Set.iUnion_const _)]
    exact (stableCore_closed_image hn).trans (closure_range_effMap _).symm
  unfold W_inf W_inf_target
  rw [hh]
  rfl

/-- With an arbitrary real norm in place of the ambient metric, the
single stable closed output is still the entire rank locus. -/
theorem stable_menu_any_norm (hn : 2 ≤ n) (N : RealNorm (HermMat 𝕜 n)) (j : ℕ) (hj : 1 ≤ j) :
    WithNorm.W_norm N
      (fun c => closure (effMap 𝕜 n m '' stableComponentSet (effMap 𝕜 n m) c)) j =
    WithNorm.W_inf_norm N (fun _ : Unit => rankLocus 𝕜 n m) := by
  let inst := (stableCore_component 𝕜 hn m).1
  unfold WithNorm.W_norm WithNorm.W_inf_norm
  rw [identical_menu_errors _ (WithNorm.ofX N '' rankLocus 𝕜 n m) _
    (fun c => by dsimp only; rw [stableCore_unique_set hn c, stableCore_closed_image hn]) _ hj]
  unfold W_inf globalClosure
  simp only [stableCore_unique_set hn, stableCore_closed_image hn, Set.iUnion_const]

end StructureCompetition.RankOneAtom
