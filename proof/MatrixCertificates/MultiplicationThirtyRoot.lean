module

public import MatrixCertificates.MultiplicationThirtyModel
public import MatrixCertificates.IntervalRoot

@[expose] public section

namespace MultiplicationBudget.Degree30
open MatrixCertificates.Dyadic

private def residual (i : Fin 31) : I := fc i + -(if i=30 then 1 else 0)
private noncomputable def Rreal (i j : Fin 31) : ℝ := (rnum i j : ℝ) / (scale : ℝ)

theorem all_near_of_checks
    (hcenter : ∀ i, chart cp i = fc i)
    (hjac : ∀ i, (chart inputJet i).slope = ji i)
    (hslope : ∀ i, 2*rowBound (errI ri ji i) ≤ scale)
    (hrow : ∀ i, rowBound (ri i) ≤ 256*scale)
    (hres : ∀ i, (dotI (ri i) (fun k=>fc k + -(if k=30 then 1 else 0))).bound ≤ 2^36)
    (y : Vec) (hy : ∀ i, |target i - y i| ≤ eta) :
    ∃ p : Fin 35 → ℝ, chart p = y := by
  have hh := roots_of_raw system target (fun i => (chart inputJet i).val) residual ri ji Rreal
    radiusRaw etaRaw (2^36) (256*scale) (2^79)
    (by norm_num [radiusRaw]) (by norm_num [etaRaw]) (by norm_num) (by norm_num [scale]) (by norm_num) (by norm_num [scale]) (by norm_num [scale,radiusRaw,etaRaw])
  have hr (i j) : (ri i j).Mem (Rreal i j) := I.mem_point _
  have hf (i) : Covers {x : Vec | ‖x‖ ≤ (radiusRaw : ℝ)/(scale : ℝ)}
      (⟨(chart inputJet i).val,ji i⟩ : Jet 31) (fun x => system x i) := by
    rw [← hjac]
    have domain : {x : Vec | ‖x‖ ≤ (radiusRaw : ℝ)/(scale : ℝ)} = cube := by
      ext x
      change ‖x‖ ≤ radius ↔ ∀ j, |x j| ≤ radius
      have nonneg : 0 ≤ radius := by norm_num [radius,radiusRaw,scale]
      simpa only [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg (x := x) nonneg)
    rw [domain]
    exact system_cover i
  have hc (i : Fin 31) : (residual i).Mem (system 0 i - target i) := by
    have ha := system_center i
    rw [hcenter] at ha
    by_cases hi : i=30
    · simpa only [residual,target,hi,ite_true,sub_eq_add_neg] using ha.add I.mem_one.neg
    · simpa only [residual,target,ite_eq_right hi,sub_eq_add_neg] using ha.add I.mem_zero.neg
  have hj (i : Fin 31) : rowBound (errI ri ji i) ≤ (2:ℤ)^79 := by
    have h := hslope i
    norm_num [scale] at h ⊢
    omega
  obtain ⟨w,_,hw⟩ := hh hr hf hc hj hres hrow y hy
  exact ⟨par w,hw⟩

end MultiplicationBudget.Degree30
