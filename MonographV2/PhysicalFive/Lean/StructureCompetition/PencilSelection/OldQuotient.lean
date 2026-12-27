module

public import StructureCompetition.PencilSelection.OldRows

/-!
# Exact change in the quotient under two old shifts

PAIR-OBSTRUCTION.md §3. Factor out the full eighth power in the
difference of reflected quotients. Derive a second identity for
the remaining series that avoids inverting any old leading row.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {P : Prefix} {F G v w : ℝ[X]}

theorem old_quotient (hs : StandardPair F G) (hv : v ∈ P.V) (hw : w ∈ P.V) :
    ∃ Z : HeadSeries,
      headQuot (F+v) (G+w) - headQuot F G = PowerSeries.X^8*Z ∧
      Z*headSeries 20 (G+w) =
        PowerSeries.X^4*headSeries 12 v-headQuot F G*headSeries 12 w := by
  let W := PowerSeries.X^4*headSeries 12 v-headQuot F G*headSeries 12 w
  have hm := hs.old hv hw
  have hz := PowerSeries.inv_mul_cancel (headSeries 20 (G+w))
    ((head_constant hm.topG).trans_ne one_ne_zero)
  have he : (headQuot (F+v) (G+w)-headQuot F G)*headSeries 20 (G+w) =
      PowerSeries.X^8*W := by
    rw [sub_mul,hm.cancel,head_add,head_add,mul_add,hs.cancel]
    have hx : headSeries 24 v = PowerSeries.X^12*headSeries 12 v :=
      head_raise (bounded_V P _ hv) 12
    have hy : headSeries 20 w = PowerSeries.X^8*headSeries 12 w :=
      head_raise (bounded_V P _ hw) 8
    rw [hx,hy]
    unfold W
    ring
  refine ⟨W*(headSeries 20 (G+w))⁻¹,?_,by rw [mul_assoc,hz,mul_one]⟩
  rw [← mul_assoc,← he,mul_assoc,mul_comm (headSeries 20 (G+w)),hz,mul_one]

theorem old_series_entry {Z : HeadSeries}
    (he : Z*headSeries 20 (G+w) =
        PowerSeries.X^4*headSeries 12 v-headQuot F G*headSeries 12 w)
    {n : ℕ} (hn : n < 4) :
    (∑ i ∈ Finset.range (n+1),PowerSeries.coeff i Z * (G+w).coeff (revAt 20 (n-i))) =
      -∑ i ∈ Finset.range (n+1), ratioAt F G i * w.coeff (revAt 12 (n-i)) := by
  have h := congrArg (PowerSeries.coeff n) he
  rw [series_product,map_sub,PowerSeries.coeff_X_pow_mul',ite_eq_right hn.not_ge,
    zero_sub,series_product] at h
  simp only [head_coeff] at h
  exact h

theorem old_series_rows (hs : StandardPair F G) (hf : F ∈ P.V*P.V) (hg : G ∈ P.V*P.V)
    (hw : w ∈ P.V) {Z : HeadSeries}
    (he : Z*headSeries 20 (G+w) =
        PowerSeries.X^4*headSeries 12 v-headQuot F G*headSeries 12 w) :
    PowerSeries.coeff 0 Z = -w.coeff 12 ∧ PowerSeries.coeff 1 Z = 0 ∧
    PowerSeries.coeff 2 Z = w.coeff 12*(G.coeff 18-F.coeff 22/2-ratioAt F G 2) ∧
    PowerSeries.coeff 3 Z = w.coeff 12*(G.coeff 17-F.coeff 21/2-ratioAt F G 3) := by
  have h₀ := old_series_entry he (by decide : 0 < 4)
  have h₁ := old_series_entry he (by decide : 1 < 4)
  have h₂ := old_series_entry he (by decide : 2 < 4)
  have h₃ := old_series_entry he (by decide : 3 < 4)
  obtain ⟨ha,hb,hc⟩ := old_rows hs hf hg hw
  have hz (n : ℕ) (hn : 12 < n) : w.coeff n = 0 :=
    coeff_eq_zero_of_natDegree_lt ((bounded_V P _ hw).trans_lt hn)
  norm_num [Finset.sum_range_succ,reversed_index,coeff_add,hs.topG,hs.ratio0,
    weak_center_G hs hg,weak_ratio1 hs hf hg,ha,hb,hc,hz 17 (by decide),hz 18 (by decide),
    hz 19 (by decide),hz 20 (by decide)] at h₀ h₁ h₂ h₃
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  refine ⟨h₀,h₁,?_,?_⟩
  · rw [h₀] at h₂
    linarith only [h₂]
  rw [h₀,h₁] at h₃
  linarith only [h₃]

end
end StructureCompetition.PencilSelection
