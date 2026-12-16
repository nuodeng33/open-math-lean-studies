import ParityChartC2Compact

/-! # The actual enlarged survivor chart is inside the physical excess cutoff for small r.
The shift in longitudinal coordinates is allowed to saturate the quadratic bound. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

theorem signedRow_cont (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (σ : ℝ) :
    Continuous (signedRow η b σ) := by
  let P := LinearMap.toContinuousLinearMap
    ({toFun := planeH b, map_add' := planeH_add b, map_smul' := planeH_smul b} : Plane →ₗ[ℝ] Hidden3)
  have hp : Continuous (fun z : Box => planeH b z.2.2) :=
    P.continuous.comp (continuous_snd.comp continuous_snd)
  have hg : Continuous (fun z : Box => terminal η z.2.1) := by unfold terminal ray; fun_prop
  have hr : Continuous (fun z : Box => sideScale η*z.1) := by fun_prop
  have hσ : Continuous (fun z : Box => σ*z.1) := by fun_prop
  exact hσ.prodMk (hg.add (hr.smul hp))

theorem signedRow_energy_zero {η : ℝ} (hη : 0 < η) (b : OrthonormalBasis (Fin 3) ℝ E3)
    {s : ℝ} (hs : 0 < s) (z : Plane) :
    energy (signedRow η b 1 (0,s,z)) = tRay η s := by
  have h := (terminal_spec hη hs).2.2.2.1
  unfold signedRow
  dsimp only
  simp only [mul_zero,zero_smul,add_zero]
  rw [←h]
  unfold energy size
  ring

theorem small_radius_energy_excess {η : ℝ} (hη : 0 < η)
    (b : OrthonormalBasis (Fin 3) ℝ E3) {K : Set (ℝ × Plane)} (hK : IsCompact K)
    (hs : ∀ y ∈ K, 0 < y.1) {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ y ∈ K, ∀ s : ℝ, |s-y.1| ≤ A*r^2 →
      energy (signedRow η b 1 (r,y))-tRay η s < δ := by
  let M := K ×ˢ Icc (-A) A
  have hM : IsCompact M := hK.prod isCompact_Icc
  let f : ℝ × ((ℝ × Plane) × ℝ) → ℝ := fun p =>
    energy (signedRow η b 1 (p.1,p.2.1))-tRay η (p.2.1.1+p.1^2*p.2.2)
  have hf : Continuous f := by
    have hz : Continuous (fun p : ℝ × ((ℝ × Plane)×ℝ) => (p.1,p.2.1)) := by fun_prop
    have hE : Continuous (energy : Row → ℝ) := by unfold energy; fun_prop
    have hT : Continuous (fun p : ℝ × ((ℝ × Plane)×ℝ) => tRay η (p.2.1.1+p.1^2*p.2.2)) := by
      unfold tRay
      fun_prop
    exact (hE.comp ((signedRow_cont η b 1).comp hz)).sub hT
  filter_upwards [uniform_compact_parameter hM (fun p _ => hf.continuousAt) hδ]
    with r hr y hy s hsy
  let k := if r=0 then 0 else (s-y.1)/r^2
  have hk : k ∈ Icc (-A) A := by
    by_cases h0 : r=0
    · simp only [k,h0,if_true,Set.mem_Icc]
      exact ⟨neg_nonpos.mpr hA,hA⟩
    · have h : |(s-y.1)/r^2| ≤ A := by
        rw [abs_div,abs_of_nonneg (sq_nonneg r)]
        exact (div_le_iff₀ (sq_pos_of_ne_zero h0)).mpr hsy
      simpa only [Set.mem_Icc,k,h0,if_false] using abs_le.mp h
  have hIdent : y.1+r^2*k=s := by
    by_cases h0 : r=0
    · have hz : s=y.1 := by
        have hh := abs_nonneg (s-y.1)
        simp only [h0,zero_pow (Nat.succ_ne_zero _),mul_zero,abs_nonpos_iff] at hsy
        exact sub_eq_zero.mp hsy
      simp [k,h0,hz]
    · simp only [k,h0,if_false]
      field_simp [h0]
      <;> ring
  have hh := hr (y,k) (show (y,k) ∈ M from ⟨hy,hk⟩)
  have hz : f (0,y,k)=0 := by
    change energy (signedRow η b 1 (0,y))-tRay η (y.1+ (0:ℝ)^2*k)=0
    simp only [zero_pow (Nat.succ_ne_zero _),zero_mul,add_zero]
    rw [show ((0:ℝ),y) = (0,y.1,y.2) from rfl,signedRow_energy_zero hη b (hs y hy),sub_self]
  rw [hz,dist_zero_right] at hh
  have H : f (r,y,k) = energy (signedRow η b 1 (r,y))-tRay η s := by
    change energy (signedRow η b 1 (r,y))-tRay η (y.1+r^2*k) = _
    rw [hIdent]
  rw [H,Real.norm_eq_abs] at hh
  exact (le_abs_self _).trans_lt hh

#print axioms small_radius_energy_excess


end MAIS.CoinLine.ParityChart
