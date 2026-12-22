module

public import StructureCompetition.Symmetric.LineLocus
public import StructureCompetition.Symmetric.RawSquareComponents
public import StructureCompetition.Symmetric.RawThinErrors

/-!
# The square proper quotient counterexample

On raw robust loci the column-to-line operation is continuous, open and
surjective. A single column reversal is invisible even when that weight
is zero. Therefore the raw paths modulo one reversal connect the entire
square robust locus upstairs. It has full closed output.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Elementwise Topology
open Filter Matrix

namespace StructureCompetition.RankOneAtom

open HermMat

variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}

def storeRobust (hm : m ≤ n)
    (P : robustLocus (rawMap (𝕜 := 𝕜) (n := n) (m := m))) : StoredRaw 𝕜 n m :=
  fun i => ((P.1 i).1,⟨(P.1 i).2, (raw_robust_independent hm P.2).ne_zero i⟩)

private lemma continuous_storeRobust (hm : m ≤ n) :
    Continuous (storeRobust (𝕜 := 𝕜) hm) :=
  continuous_pi fun i => (((continuous_apply i).comp continuous_subtypeVal).fst).prodMk
    (((continuous_apply i).comp continuous_subtypeVal).snd.subtype_mk _)

private lemma storeRobust_open (hm : m ≤ n) : IsOpenMap (storeRobust (𝕜 := 𝕜) hm) := by
  intro U hU
  have he : storeRobust hm '' U = storedRawVal ⁻¹' (Subtype.val '' U) := by
    ext P
    constructor
    · rintro ⟨Q,hQ,rfl⟩; exact ⟨Q,hQ,rfl⟩
    · rintro ⟨⟨Q,hQ⟩,h,rfl⟩
      exact ⟨_,h,rfl⟩
  rw [he]
  exact ((isOpen_robustLocus rawMap).isOpenMap_subtypeVal _ hU).preimage continuous_storedRawVal

/-- Forget orientations and lengths on the actual robust domain. -/
noncomputable def robustStoreLines (hn : 0 < n) (hm : m ≤ n)
    (P : robustLocus (rawMap (𝕜 := 𝕜) (n := n) (m := m))) :
    robustLocus (lineMap (𝕜 := 𝕜) (n := n) (m := m)) :=
  ⟨storeLines (storeRobust hm P), (storeLines_robust_iff hn _).mpr P.2⟩

theorem continuous_robustStoreLines (hn : 0 < n) (hm : m ≤ n) :
    Continuous (robustStoreLines (𝕜 := 𝕜) hn hm) :=
  (continuous_storeLines.comp (continuous_storeRobust hm)).subtype_mk _

theorem robustStoreLines_open (hn : 0 < n) (hm : m ≤ n) :
    IsOpenMap (robustStoreLines (𝕜 := 𝕜) hn hm) :=
  (storeLines_open.comp (storeRobust_open hm)).subtype_mk _

theorem robustStoreLines_surjective (hn : 0 < n) (hm : m ≤ n) :
    Function.Surjective (robustStoreLines (𝕜 := 𝕜) hn hm) := by
  rintro ⟨x,hx⟩
  obtain ⟨P,rfl⟩ := storeLines_surjective x
  exact ⟨⟨storedRawVal P, (storeLines_robust_iff hn P).mp hx⟩,rfl⟩

lemma robustStoreLines_output (hn : 0 < n) (hm : m ≤ n)
    (P : robustLocus (rawMap (𝕜 := 𝕜) (n := n) (m := m))) :
    lineMap (robustStoreLines hn hm P).1 = rawMap P.1 :=
  lineMap_storeLines (storeRobust hm P)

lemma robustStoreLines_reverse (hn : 0 < n) (k : Fin n)
    (Q : robustLocus (rawMap (𝕜 := 𝕜) (n := n) (m := n))) :
    robustStoreLines hn le_rfl ⟨rawReverse k Q.1, rawReverse_robust k Q.2⟩ =
      robustStoreLines hn le_rfl Q := by
  apply Subtype.ext
  funext j
  apply Prod.ext
  · by_cases h : j = k <;>
      simp [robustStoreLines, storeLines, storeLine, storeRobust, rawReverse, h, vectorMass]
  · apply (lineOf_eq_iff _ _).mpr
    by_cases h : j = k
    · exact ⟨-1,neg_ne_zero.mpr one_ne_zero,by simp [storeRobust,rawReverse,h]⟩
    · exact ⟨1,one_ne_zero,by simp [storeRobust,rawReverse,h]⟩

theorem line_square_dense (hn : 0 < n) :
    Dense (robustLocus (lineMap (𝕜 := 𝕜) (n := n) (m := n))) := by
  have hd := storeLines_surjective.denseRange.dense_image continuous_storeLines
    ((raw_square_dense (𝕜 := 𝕜) (n := n)).preimage storedRawVal_open)
  apply hd.mono
  rintro _ ⟨P,hP,rfl⟩
  exact (storeLines_robust_iff hn _).mpr hP

theorem line_square_pathConnected (hn : 0 < n) :
    IsPathConnected (robustLocus (lineMap (𝕜 := 𝕜) (n := n) (m := n))) := by
  have : Nonempty (LineSpace 𝕜 n) := line_nonempty 𝕜 hn
  obtain ⟨x,hx⟩ := (line_square_dense (𝕜 := 𝕜) hn).nonempty
  rw [isPathConnected_iff_pathConnectedSpace]
  refine ⟨⟨⟨x,hx⟩⟩,fun y z => ?_⟩
  obtain ⟨P,rfl⟩ := robustStoreLines_surjective hn le_rfl y
  obtain ⟨Q,rfl⟩ := robustStoreLines_surjective hn le_rfl z
  let i : Fin n := ⟨0,hn⟩
  rcases raw_square_join_or_reverse i P.2 Q.2 with h|h
  · exact h.joined_subtype.map (continuous_robustStoreLines hn le_rfl)
  · rw [← robustStoreLines_reverse hn i Q]
    exact h.joined_subtype.map (continuous_robustStoreLines hn le_rfl)

theorem line_square_nonsingular_mem (hn : 0 < n)
    (c : ConnectedComponents (robustLocus (lineMap (𝕜 := 𝕜) (n := n) (m := n))))
    {Y : HermMat 𝕜 n} (hy : Y.1.rank = n) : Y ∈ lineMap '' componentSet lineMap c := by
  let inst := isPathConnected_iff_pathConnectedSpace.mp (line_square_pathConnected (𝕜 := 𝕜) hn)
  obtain ⟨x,hx,rfl⟩ := lineMap_full_rank_image hn Y hy
  exact ⟨x,⟨hx,Subsingleton.elim _ _⟩,rfl⟩



theorem line_square_component (hn : 0 < n) :
    Nonempty (ConnectedComponents (robustLocus (lineMap (𝕜 := 𝕜) (n := n) (m := n)))) ∧
    Subsingleton (ConnectedComponents (robustLocus (lineMap (𝕜 := 𝕜) (n := n) (m := n)))) := by
  let inst := isPathConnected_iff_pathConnectedSpace.mp (line_square_pathConnected (𝕜 := 𝕜) hn)
  exact ⟨inferInstance,inferInstance⟩

theorem line_square_full_output (hn : 0 < n)
    (c : ConnectedComponents (robustLocus (lineMap (𝕜 := 𝕜) (n := n) (m := n)))) :
    lineOutputs 𝕜 n n c = Set.univ := by
  let inst := (line_square_component (𝕜 := 𝕜) hn).2
  have h : componentSet lineMap c = robustLocus (lineMap (𝕜 := 𝕜) (n := n) (m := n)) :=
    Set.Subset.antisymm (componentSet_subset_robustLocus _ _) fun _ hx =>
      ⟨hx,Subsingleton.elim _ _⟩
  rw [lineOutputs,h]
  apply Set.eq_univ_of_forall
  intro Y
  obtain ⟨x,rfl⟩ : Y ∈ Set.range (lineMap (m := n)) := by
    rw [lineMap_range hn, rankLocus_univ le_rfl]; trivial
  exact image_closure_subset_closure_image continuous_lineMap ⟨x,line_square_dense hn x,rfl⟩

theorem line_square_errors (hn : 0 < n) (N : RealNorm (HermMat 𝕜 n)) :
    WithNorm.W_inf_norm N (lineOutputs 𝕜 n n) = 0 ∧
    ∀ j ≥ 1, WithNorm.W_norm N (lineOutputs 𝕜 n n) j = 0 := by
  obtain ⟨⟨c⟩,-⟩ := line_square_component (𝕜 := 𝕜) hn
  exact errors_of_full_output N ⟨c,line_square_full_output hn c⟩

/-- One inactive but retained basis direction witnesses strict failure
of the robust-locus identity for the proper projection. -/
theorem line_square_strict_robust (hn : 2 ≤ n) :
    lineCollapse ⁻¹' robustLocus (effMap 𝕜 n n) ⊂
      robustLocus (lineMap (𝕜 := 𝕜) (n := n) (m := n)) := by
  have hp : 0 < n := by omega
  constructor
  · exact fun x h => line_full_rank_robust hp
      ((robust_iff_full_rank hn le_rfl (lineCollapse x)).mp h)
  · obtain ⟨x,hx⟩ := (line_square_pathConnected (𝕜 := 𝕜) hp).nonempty
    let k : Fin n := ⟨0,hp⟩
    let y : LineInput 𝕜 n n := fun i => (if i = k then 0 else 1, (x i).2)
    have hy : y ∈ robustLocus lineMap := by
      apply (line_square_robust_iff hp _).mpr
      refine ⟨((line_square_robust_iff hp x).mp hx).1, ?_⟩
      have he : {i | (y i).1 = 0} = {k} := by ext i; simp [y]
      rw [he]; exact Set.subsingleton_singleton
    intro h
    exact robust_no_zero hn le_rfl (show lineCollapse y ∈ robustLocus (effMap 𝕜 n n) from h hy) k
      ((lineProject_zero_iff _).mpr (by simp [y]))

/-- SYMMETRIC §1: a proper quotient with connected fibers changes the optimal
fixed error for every real output norm, while the adaptive error stays zero. -/
theorem line_square_counterexample (hn : 2 ≤ n) (N : RealNorm (HermMat 𝕜 n)) :
    let q := lineCollapse (𝕜 := 𝕜) (n := n) (m := n)
    IsProperMap q ∧ Topology.IsQuotientMap q ∧ (∀ A, IsConnected (q ⁻¹' {A})) ∧
    ¬ IsOpenMap q ∧ lineMap = effMap 𝕜 n n ∘ q ∧
    WithNorm.W_inf_norm N (lineOutputs 𝕜 n n) = 0 ∧
    WithNorm.W_inf_norm N (outputs 𝕜 n n) = 0 ∧
    WithNorm.W_norm N (lineOutputs 𝕜 n n) 1 = 0 ∧
    0 < WithNorm.W_norm N (outputs 𝕜 n n) 1 := by
  have hp : 0 < n := by omega
  obtain ⟨hu,hu'⟩ := line_square_errors hp N
  obtain ⟨hd,hd'⟩ := component_every_norm_gap hn N
  exact ⟨lineCollapse_proper,lineCollapse_quotient hp,
    fun A => (lineCollapse_fiber_pathConnected hp A).isConnected,
    lineCollapse_not_open hn hp,rfl,hu,hd,hu' 1 le_rfl,hd'⟩

end StructureCompetition.RankOneAtom
