module

public import StructureCompetition.Symmetric.LineSpare
public import StructureCompetition.Symmetric.LineThin
public import StructureCompetition.Symmetric.RawProjection
public import StructureCompetition.Symmetric.RawOvercomplete
public import StructureCompetition.Symmetric.RawThinNativeOperator

@[expose] public section
open scoped Matrix Matrix.Norms.Elementwise Topology
open Filter
namespace StructureCompetition.RankOneAtom
open HermMat
variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}




/-- Same admissible signals, three policies for information retained at zero.
All comparisons below are on the unit sphere of the *chosen* norm. -/
theorem three_policies_thin (h2 : 2 ≤ m) (hm : m < n) (N : RealNorm (HermMat 𝕜 n)) :
    let E := WithNorm.ofX N ∘ effMap 𝕜 n m
    let L := WithNorm.ofX N ∘ lineMap (m := m)
    let A := WithNorm.ofX N ∘ rawMap (m := m)
    let K := Metric.sphere (0 : WithNorm N) 1
    W_inf_R E K = W_inf_R L K ∧ W_inf_R E K = W_inf_R A K ∧
    ∀ j, W_R E K j = W_R L K j ∧ W_R E K j = W_R A K j := by
  obtain ⟨hi,he⟩ := effective_native_outputs (m := m) N
  obtain ⟨li,le⟩ := robust_norm_menus N (lineMap (m := m))
  obtain ⟨ri,re⟩ := robust_norm_menus N (rawMap (m := m))
  obtain ⟨li',le'⟩ := line_thin_errors h2 hm N
  obtain ⟨ri',re'⟩ := raw_thin_errors h2 hm N
  exact ⟨hi.trans (li.trans li').symm,hi.trans (ri.trans ri').symm, fun j =>
    ⟨(he j).trans ((le j).trans (le' j)).symm,(he j).trans ((re j).trans (re' j)).symm⟩⟩

/-- At the square and overcomplete budgets the line-marked and raw policies
both give zero error with a single label. -/
theorem retained_policies_full (hn : 1 ≤ n) (hm : n ≤ m) (N : RealNorm (HermMat 𝕜 n)) :
    let L := WithNorm.ofX N ∘ lineMap (m := m)
    let A := WithNorm.ofX N ∘ rawMap (m := m)
    let K := Metric.sphere (0 : WithNorm N) 1
    W_inf_R L K = 0 ∧ W_inf_R A K = 0 ∧
    ∀ j ≥ 1, W_R L K j = 0 ∧ W_R A K j = 0 := by
  obtain ⟨hi,he⟩ := line_all_menus hn hm N
  obtain ⟨li,le⟩ := robust_norm_menus N (lineMap (m := m))
  obtain ⟨ri,re⟩ := raw_native_full N (raw_exists_full_output hn hm)
  exact ⟨li.trans hi,ri,fun j hj => ⟨(le j).trans (he j hj),re j hj⟩⟩

/-- Dropping openness from INTRINSIC Theorem 2 fails even for a proper
connected-fiber quotient, uniformly for capacities 1 through n. -/
theorem proper_counterexample_native (hn : 2 ≤ n) (N : RealNorm (HermMat 𝕜 n))
    {j : ℕ} (hj : 1 ≤ j) :
    let q := lineCollapse (𝕜 := 𝕜) (n := n) (m := n)
    let E := WithNorm.ofX N ∘ effMap 𝕜 n n
    let K := Metric.sphere (0 : WithNorm N) 1
    IsProperMap q ∧ Topology.IsQuotientMap q ∧ (∀ A, IsConnected (q ⁻¹' {A})) ∧
      ¬ IsOpenMap q ∧ W_inf_R E K = 0 ∧ W_inf_R (E ∘ q) K = 0 ∧
      W_R (E ∘ q) K j = 0 ∧ (W_R (E ∘ q) K j < W_R E K j ↔ j ≤ n) := by
  have hn' : 1 ≤ n := by omega
  obtain ⟨hi,hpos,-⟩ := effective_native_square_threshold hn N hj
  obtain ⟨li,-,le⟩ := retained_policies_full hn' le_rfl N
  refine ⟨lineCollapse_proper,lineCollapse_quotient hn',
    fun x => (lineCollapse_fiber_pathConnected hn' x).isConnected,
    lineCollapse_not_open hn hn', hi, li, (le j hj).1, ?_⟩
  exact ((congrArg (fun z => z < W_R (WithNorm.ofX N ∘ effMap 𝕜 n n)
    (Metric.sphere (0 : WithNorm N) 1) j) (le j hj).1).to_iff).trans hpos

end StructureCompetition.RankOneAtom
