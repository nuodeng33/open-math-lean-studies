import ParityChartPrimeSectorLogic

/-! Index all actual open-sector masks by the canonical 69 prefixes and
67 proper suffixes in coin order. The coefficient table is the signed
two-coordinate Appendix B residue, not a discretization of the chart. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace Classical
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

def omittedE (m : Choice) : ℤ :=
  13489 * Length827Bridge.skipped .count m 68 +
  2530615 * Length827Bridge.skipped .price m 68 -
  2181792 * Length827Bridge.skipped .coin m 68

set_option maxHeartbeats 1400000 in
theorem sectorE_distinct :
    ((List.range 136).map (fun k => omittedE (sectorMask k) % 1361)).Nodup := by
  decide +kernel

theorem openMask_e_residue_inj {b : OrthonormalBasis (Fin 3) ℝ E3} {m n : OpenMasks b}
    (h : (omittedE (openChoice m) : PR) = (omittedE (openChoice n) : PR)) : m=n := by
  obtain ⟨k,hk,hm⟩ := openMask_sector m
  obtain ⟨l,hl,hn⟩ := openMask_sector n
  have he (M N : Choice) (hq : ∀ i, 1 ≤ i → i ≤ 68 →
      Length827Bridge.onTie M i = Length827Bridge.onTie N i) : omittedE M=omittedE N := by
    unfold omittedE
    rw [same_omissions _ _ _ hq,same_omissions _ _ _ hq,same_omissions _ _ _ hq]
  rw [he _ _ hm, he _ _ hn] at h
  have hh := (ZMod.intCast_eq_intCast_iff' _ _ 1361).mp h
  have hkl := List.inj_on_of_nodup_map sectorE_distinct (List.mem_range.mpr hk)
    (List.mem_range.mpr hl) hh
  subst l
  exact onTie_mask_inj (fun i hi hj => (hm i hi hj).trans (hn i hi hj).symm)

#print axioms openMask_sector
#print axioms sectorE_distinct
#print axioms openMask_e_residue_inj


end MAIS.CoinLine.ParityChart
