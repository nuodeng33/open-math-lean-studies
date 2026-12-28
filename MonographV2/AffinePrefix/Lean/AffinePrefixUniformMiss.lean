import AffinePrefixUniformExclusion
namespace StructureCompetition.PrefixFamilies
open Polynomial MF25.PrefixTwenty.Arm
open scoped Polynomial
noncomputable section
theorem all_parameter_miss24 :
    ∃ ε>0, ∀ (K : ℝ), 0 ≤ K →
    ∀ (Y W : ℝ[X]), RootAtInfinity 12 Y W →
    Y.natDegree=24 → Y.Monic →
    4*(K+1) < W.coeff 11 → 4*(K+1) < (W^2-Y).coeff 11 →
    (∀ i : ℕ, 3 ≤ i → i ≤ 10 → abs (W.coeff i) < ε ∧ abs ((W^2-Y).coeff i) < ε) →
    ∀ (θ : Parameters) (a q : ℝ), a≠0 →
    runs θ 2 (linearAffine a (q+a*θ.u/4) Y) →
    0<8*(depressedA θ)^3-5*(depressedB θ)^2 ∧
    (K+1)^2 < a^2*depressedA θ := by
  obtain ⟨ε,hε,hu⟩ := gate_exclusion_uniform
  refine ⟨ε,hε,?_⟩
  intro K hK Y W root dy my hW hR hs θ a q ha hrun
  have rp : 0 < (W^2-Y).coeff 11 := by linarith
  have hr := (runs_transformed_iff ha).mpr hrun
  obtain ⟨t,ht,hF,hG⟩ := normalize24_necessity root dy my (transformed θ a q) rp.ne' hr
  let H := H24 Y W t
  let z := armZ H
  have hz : 2*(K+1)*(1+t)<z := by
    have h := mul_lt_mul_of_pos_left hR ht
    change _<armZ (H24 Y W t)
    rw [H24_Z]
    nlinarith
  have hzt : 1+t ≤ z := by nlinarith [mul_nonneg hK ht.le]
  have hz1 : 1 ≤ z := by linarith
  have hzpos : 0<z := by linarith
  have rows (i : ℕ) (hi : 3 ≤ i) (hj : i ≤ 10) : |normRows H i|<ε := by
    obtain ⟨hw,hr⟩ := hs i hi hj
    have hc : |H.coeff i|<ε*(1+t) := by
      change |(H24 Y W t).coeff i|<_
      rw [H24,coeff_add,coeff_C_mul]
      calc
        _ ≤ |W.coeff i|+|t*(W^2-Y).coeff i| := abs_add_le ..
        _ = |W.coeff i|+t*|(W^2-Y).coeff i| := by rw [abs_mul,abs_of_pos ht]
        _ < _ := by nlinarith [mul_lt_mul_of_pos_left hr ht]
    have hp : z ≤ z^(12-i) := by
      have hle : 1 ≤ 12-i := by omega
      simpa only [pow_one] using (pow_le_pow_right₀ hz1 hle)
    rw [normRows,abs_div,abs_of_pos (pow_pos hzpos _),div_lt_iff₀ (pow_pos hzpos _)]
    exact hc.trans_le (mul_le_mul_of_nonneg_left (hzt.trans hp) hε.le)
  obtain ⟨hm,hd⟩ := H24_head root t
  obtain ⟨hbig,hpos⟩ := hu H hd hm hzpos rows θ a q hF hG
  constructor
  · have ap : 0<a^6 := by rw [show 6=3*2 by decide,pow_mul]; exact sq_pos_of_ne_zero (pow_ne_zero _ ha)
    exact (mul_pos_iff.mp hpos).resolve_right (fun h => (not_lt_of_ge ap.le) h.1) |>.2
  · have hza : 2*(K+1)<z := by nlinarith [mul_pos (show 0<K+1 by linarith) ht]
    have hp := mul_pos (sub_pos.mpr hza) (show 0<z+2*(K+1) by linarith)
    change z^2/4<a^2*depressedA θ at hbig
    nlinarith
#print axioms all_parameter_miss24
end
end StructureCompetition.PrefixFamilies
