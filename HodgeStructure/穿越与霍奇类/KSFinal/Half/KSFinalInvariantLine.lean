import KSFinalUnmarked

namespace KSFinal
noncomputable section
open Forms KSFull
namespace Actual

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)



theorem multiplicity_adjoint (z : QMat) (hz : z ∈ multiplicity) :
    (adjoint χ skew).ρ z ∈ multiplicity :=
  table.reverse_commutes (adjoint χ skew) table_self ⟨z,hz⟩

theorem input_mask {u : QMat} (hu : AxisInput u) (z : QMat) (hz : z ∈ multiplicity) :
    ∃ c : ℚ, (adjoint χ skew).mask (u*z) = c • u := by
  let J := adjoint χ skew
  have he : J.ρ z ∈ multiplicity := multiplicity_adjoint z hz
  have h' : J.mask z ∈ multiplicity := by
    rw [Adjoint.mask_val]
    exact multiplicity.smul_mem (multiplicity.add_mem hz he) _
  obtain ⟨c,hc⟩ := table.common_scalar χ skew table_self (Or.inr (by decide)) (by decide)
    _ h' (J.mask_image _)
  refine ⟨c,?_⟩
  change J.mask (u*z) = _
  have hh : J.ρ u = u := hu.fixed
  rw [Adjoint.mask_val,J.reverse,hh,← hu.central _ he,← mul_add,← mul_smul_comm,
    ← J.mask_val,← hc,mul_smul_comm,mul_one]

theorem input_signal {u : QMat} (hu : AxisInput u) :
    table.response (tr ℚ KSFull.C) u = (46:ℚ) • u := by
  have hh : table.proj (tr ℚ KSFull.C) u = u := hu.projected
  have h1 : tr ℚ KSFull.C 1 = (32:ℕ) := by
    exact (Matrix.trace_one (n := KSFull.C) (R := ℚ)).trans (by norm_num [KSFull.C])
  have h := table.response_gain _ Matrix.trace_mul_comm h1 (by decide) u
  rw [hh,KSFinal.signal] at h
  norm_num [Axis] at h
  exact h

theorem unmarked_preserves {u : QMat} (hu : AxisInput u) :
    unmarked ≤ preserves u := by
  apply Algebra.adjoin_le
  intro P hp
  rcases hp with rfl|rfl|rfl|⟨b,hb,h⟩
  · intro z hz
    obtain ⟨c,hc⟩ := input_mask hu z hz
    have h1 : tr ℚ KSFull.C 1 = (32:ℕ) := by
      exact (Matrix.trace_one (n := KSFull.C) (R := ℚ)).trans (by norm_num [KSFull.C])
    have hv : tr ℚ KSFull.C 1 ≠ 0 := by rw [h1];norm_num
    refine ⟨(c*46) • (1:QMat),multiplicity.smul_mem multiplicity.one_mem _,?_⟩
    rw [← packet_measured one_ne_zero,
      observe_packet table χ skew (compatible one_ne_zero) hv,mul_apply_eq_comp,hc,
      map_smul,input_signal hu,smul_smul,mul_smul_comm,mul_one]
  · intro z hz
    have h := multiplicity_adjoint _ hz
    refine ⟨_,h,?_⟩
    rw [Adjoint.reverse,hu.fixed,hu.central _ h]
  · intro z hz
    exact ⟨0,multiplicity.zero_mem,by rw [LinearMap.smulRight_apply,hu.vanishes _ hz,
      zero_smul,mul_zero]⟩
  · rcases h with rfl|rfl
    · intro z hz
      refine ⟨b*z,multiplicity.mul_mem hb hz,?_⟩
      change b*(u*z) = u*(b*z)
      rw [← mul_assoc,← hu.central _ hb,mul_assoc]
    · intro z hz
      exact ⟨z*b,multiplicity.mul_mem hz hb,mul_assoc _ _ _⟩

theorem null_vanish {u : QMat} (hu : AxisInput u) (huu : u*u=0)
    (A : O) (ha : A ∈ unmarked) : tr ℚ KSFull.C (u*A u) = 0 := by
  obtain ⟨t,_,ht⟩ := unmarked_preserves hu ha 1 multiplicity.one_mem
  rw [mul_one] at ht
  rw [ht,← mul_assoc,huu,zero_mul,map_zero]

theorem no_cross (A : O) (ha : A ∈ unmarked) : euclidean.separates plus minus A := by
  constructor
  · rw [Energy.frobenius_val,null_pair.2.1]
    exact null_vanish plus_input null_pair.2.2.1 A ha
  · rw [Energy.frobenius_val,null_pair.1]
    exact null_vanish minus_input null_pair.2.2.2 A ha

end Actual

end
end KSFinal
