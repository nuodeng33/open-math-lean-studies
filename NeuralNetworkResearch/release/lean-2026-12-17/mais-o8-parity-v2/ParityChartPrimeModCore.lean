import ParityChartPrimeNormalize

/-! Original Appendix B.1–B.2 integer normalization. No mask is assumed
fixed and no chart coefficient is rounded. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace Classical
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

theorem dg_prime_coord (m : Choice) (f : Length827Grid.Field) :
    (dgCoord m f:PR)=-(Length827Grid.A:PR)*(Length827Grid.top f:PR) := by
  rw [dgCoord,Length827Grid.weighted,Length827Grid.top_totals]
  simp only [Int.cast_sub,Int.cast_mul]
  have hd : (Length827Grid.D:PR)=0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 1361).mpr
    exact ⟨227,by norm_num [Length827Grid.D]⟩
  rw [hd,zero_mul,zero_mul,zero_sub,sub_zero,neg_mul]


#print axioms dg_prime_coord


end MAIS.CoinLine.ParityChart
