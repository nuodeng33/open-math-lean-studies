module

public import StructureCompetition.Symmetric.LineRaw
public import StructureCompetition.Symmetric.RawSquareObstruction
public import Mathlib.Topology.LocalAtTarget

/-!
# Robust loci with a retained line in every slot

Independence is tested on the sum of the unweighted projections and
is equivalent to independence of any family of vector representatives.
Below the square budget the projection identifies the two robust loci.
At the square budget a single zero coefficient is allowed upstairs.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Elementwise Topology
open Filter Matrix

namespace StructureCompetition.RankOneAtom

open HermMat

variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}

/-- Test independence of the stored lines without choosing representatives. -/
def LineIndependent (x : LineInput 𝕜 n m) : Prop :=
  (effMap 𝕜 n m (fun i => (x i).2.1)).1.rank = m

theorem lineIndependent_iff (x : LineInput 𝕜 n m) (v : Fin m → StoredVector 𝕜 n)
    (hv : ∀ i, lineOf (v i) = (x i).2) :
    LineIndependent x ↔ LinearIndependent 𝕜 (fun i => (v i).1) := by
  let P : Raw 𝕜 n m := fun i => ((vectorMass (v i).1)⁻¹, (v i).1)
  have he : (fun i => (x i).2.1) = collapse P :=
    funext fun i => congrArg Subtype.val (hv i).symm
  rw [LineIndependent, he]
  exact (raw_full_rank_iff P).trans (and_iff_left (fun i =>
    inv_ne_zero (vectorMass_pos (v i).2).ne'))

lemma lineIndependent_storeLines (P : StoredRaw 𝕜 n m) :
    LineIndependent (storeLines P) ↔ LinearIndependent 𝕜 (fun i => (storedRawVal P i).2) :=
  lineIndependent_iff _ (fun i => (P i).2) (fun _ => rfl)

theorem lineMap_full_rank_iff (x : LineInput 𝕜 n m) :
    (lineMap x).1.rank = m ↔ LineIndependent x ∧ ∀ i, (x i).1 ≠ 0 := by
  obtain ⟨P,rfl⟩ := storeLines_surjective x
  rw [lineMap_storeLines, raw_full_rank_iff, lineIndependent_storeLines]
  exact and_congr_right fun _ => forall_congr' fun i =>
    not_congr (storeLine_trace_zero_iff (P i)).symm

theorem line_thin_robust_iff (hn : 0 < n) (hm : m < n) (x : LineInput 𝕜 n m) :
    x ∈ robustLocus lineMap ↔ LineIndependent x ∧ ∀ i, (x i).1 ≠ 0 := by
  rw [← lineMap_full_rank_iff]
  obtain ⟨P,rfl⟩ := storeLines_surjective x
  rw [storeLines_robust_iff hn, raw_thin_robust_iff_full_rank hm, lineMap_storeLines]

theorem line_thin_robust_eq (h2 : 2 ≤ m) (hm : m < n) :
    robustLocus (lineMap (𝕜 := 𝕜) (n := n) (m := m)) =
      lineCollapse ⁻¹' robustLocus (effMap 𝕜 n m) := by
  ext x
  rw [line_thin_robust_iff (by omega) hm, ← lineMap_full_rank_iff, Set.mem_preimage,
    robust_iff_full_rank h2 hm.le]
  rfl

theorem line_square_robust_iff (hn : 0 < n) (x : LineInput 𝕜 n n) :
    x ∈ robustLocus lineMap ↔ LineIndependent x ∧ {i | (x i).1 = 0}.Subsingleton := by
  obtain ⟨P,rfl⟩ := storeLines_surjective x
  have he : {i | (storeLines P i).1 = 0} = {i | (storedRawVal P i).1 = 0} :=
    Set.ext fun i => storeLine_trace_zero_iff (P i)
  rw [storeLines_robust_iff hn,raw_square_robust_iff,lineIndependent_storeLines,he]

lemma line_full_rank_robust (hn : 0 < n) {x : LineInput 𝕜 n m} (hr : (lineMap x).1.rank = m) :
    x ∈ robustLocus lineMap := by
  obtain ⟨P,rfl⟩ := storeLines_surjective x
  rw [lineMap_storeLines] at hr
  exact (storeLines_robust_iff hn _).mpr (raw_full_rank_robust hr)

theorem lineMap_full_rank_image (hn : 0 < n) (Y : HermMat 𝕜 n) (hr : Y.1.rank = m) :
    Y ∈ lineMap '' robustLocus (lineMap (𝕜 := 𝕜) (n := n) (m := m)) := by
  obtain ⟨x, rfl⟩ : Y ∈ Set.range (lineMap (m := m)) := by
    rw [lineMap_range hn]
    exact hr.le
  exact ⟨x,line_full_rank_robust hn hr,rfl⟩

/-- The product projection is a homeomorphism over every set of tuples
with no zero entries. Properness gives continuity of the inverse. -/
noncomputable def lineCollapseHomeomorph (hn : 0 < n) (S : Set (Fin m → RankOneAtom 𝕜 n))
    (hs : ∀ A ∈ S, ∀ i, A i ≠ 0) : (lineCollapse ⁻¹' S) ≃ₜ S := by
  have hb : Function.Bijective (S.restrictPreimage lineCollapse) := by
    refine ⟨?_, S.restrictPreimage_surjective (lineCollapse_surjective hn)⟩
    intro x y he
    have he' : lineCollapse x.1 = lineCollapse y.1 := congrArg Subtype.val he
    exact Subtype.ext (funext fun i => lineProject_injective_off_zero
      (hs (lineCollapse x.1) x.2 i) (congrFun he' i))
  have hc := lineCollapse_proper.restrictPreimage S
  exact (Equiv.ofBijective _ hb).toHomeomorphOfContinuousClosed hc.continuous hc.isClosedMap

/-- Full-rank sign fibers upstairs, also used at the square budget. -/
noncomputable def lineWordFiber (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (s : Fin m → Bool) :=
  lineCollapse ⁻¹' wordFiber 𝕜 n s

theorem lineWordFiber_pathConnected (h2 : 2 ≤ m) (hm : m ≤ n) (s : Fin m → Bool) :
    IsPathConnected (lineWordFiber 𝕜 n s) := by
  let e := lineCollapseHomeomorph (by omega) (wordFiber 𝕜 n s)
    (fun _ h => robust_no_zero h2 hm h.1)
  let inst := isPathConnected_iff_pathConnectedSpace.mp
    (wordFiber_pathConnected (𝕜 := 𝕜) h2 hm s)
  exact isPathConnected_iff_pathConnectedSpace.mpr e.symm.pathConnectedSpace

lemma lineWordFiber_subset_robust (h2 : 2 ≤ m) (hm : m ≤ n) (s : Fin m → Bool) :
    lineWordFiber 𝕜 n s ⊆ robustLocus lineMap := by
  intro x hx
  exact line_full_rank_robust (by omega)
    ((robust_iff_full_rank h2 hm (lineCollapse x)).mp hx.1)

theorem lineWordFiber_image (hn : 0 < n) (s : Fin m → Bool) :
    lineMap '' lineWordFiber 𝕜 n s = effMap 𝕜 n m '' wordFiber 𝕜 n s := by
  change (effMap 𝕜 n m ∘ lineCollapse) '' (lineCollapse ⁻¹' wordFiber 𝕜 n s) = _
  rw [Set.image_comp, Set.image_preimage_eq _ (lineCollapse_surjective hn)]

noncomputable def lineOutputs (𝕜 : Type*) [RCLike 𝕜] (n m : ℕ)
    (c : ConnectedComponents (robustLocus (lineMap (𝕜 := 𝕜) (n := n) (m := m)))) :
    Set (HermMat 𝕜 n) := closure (lineMap '' componentSet lineMap c)


end StructureCompetition.RankOneAtom
