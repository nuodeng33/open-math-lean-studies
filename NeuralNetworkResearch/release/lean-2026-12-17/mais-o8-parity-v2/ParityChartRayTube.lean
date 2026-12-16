import ParityChartDetLimit
import ParityGuard
/-! # The fixed full mask and the actual compact terminal arc for (9). -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

def zeroState (η s : ℝ) : State := fun _ => (0,terminal η s)

def lineEnd (η : ℝ) : ℝ →L[ℝ] Flat 1 :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (coords 1 (zeroState η 1))

theorem lineEnd_spec (η s : ℝ) :
    lineEnd η s = coords 1 (zeroState η s) := by
  change s • coords 1 (zeroState η 1) = _
  rw [←map_smul]
  congr 1
  funext i
  simp only [Pi.smul_apply,zeroState,Prod.smul_mk,smul_eq_mul,mul_zero,terminal,ray,
    one_mul,smul_smul,div_eq_mul_inv]

theorem lineEnd_dist_sq (η s : ℝ) (S : State) :
    dist (coords 1 S) (lineEnd η s)^2 = distSq (terminal η s) S := by
  rw [dist_eq_norm,lineEnd_spec,←map_sub,flat_norm,distSq]
  change ((S 0).1-0)^2+size (u S-terminal η s) = size (u S-terminal η s)+(a S)^2
  rw [sub_zero,add_comm]

attribute [local irreducible] pattern

set_option maxRecDepth 2048 in
theorem compatible_terminal {η s : ℝ} (he : 0 < η) (hs : 0 < s) (m : Choice) (i : Site) :
    (if i ∈ pattern m then g (terminal η s) i ^ 2 else 0) =
      max (g (terminal η s) i) 0 ^ 2 := by
  have hr : 0 < s/√η := by positivity
  have hg : g (terminal η s) i = (s/√η)/9924*(H i:ℝ) := ray_height _ i
  rcases lt_trichotomy (H i) 0 with hn|h0|hp
  · have hnot : i ∉ pattern m := fun h => by
      rcases (pattern_iff (m:=m) (i:=i)).mp h with h|h <;> omega
    have hz : g (terminal η s) i ≤ 0 := by
      rw [hg]
      apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
      exact_mod_cast hn.le
    rw [if_neg hnot,max_eq_right hz,zero_pow (by decide)]
  · rw [hg,h0,Int.cast_zero,mul_zero,max_self,zero_pow (by decide)]
    split <;> rfl
  · have hmem : i ∈ pattern m := (pattern_iff (m:=m) (i:=i)).mpr (Or.inl hp)
    have hz : 0 ≤ g (terminal η s) i := by
      rw [hg]
      apply mul_nonneg (by positivity)
      exact_mod_cast hp.le
    rw [if_pos hmem,max_eq_left hz]

theorem frozen9_on_ray {η slo shi qlo d : ℝ} (he : 0 < η)
    (hlo : 0 < qlo) (hlo' : qlo ≤ 1) (hd : 0 < d)
    (hspec : ∀ s ∈ Icc slo shi, 0 < s ∧ qlo ≤ qRay s)
    (m : Choice) :
    ∃ δ > 0, InjOn (frozen4 η (pattern m)) (Metric.thickening δ (lineEnd η '' Icc slo shi)) ∧
      ∀ s ∈ Icc slo shi, ∀ S : State, dist (coords 1 S) (lineEnd η s) < δ →
        (1-d)*qRay s ≤ |(fderiv ℝ (frozen4 η (pattern m)) (coords 1 S)).det| := by
  have hK : IsCompact (lineEnd η '' Icc slo shi) := isCompact_Icc.image (lineEnd η).continuous
  have hc : Convex ℝ (lineEnd η '' Icc slo shi) := (convex_Icc slo shi).linear_image (lineEnd η).toLinearMap
  have hT : ∀ x ∈ lineEnd η '' Icc slo shi, let S := (coords 1).symm x
      a S = 0 ∧ qlo ≤ limitQ η (u S)-1 ∧
        ∀ i : Site, (if i ∈ pattern m then g (u S) i ^ 2 else 0) = max (g (u S) i) 0 ^ 2 := by
    rintro _ ⟨s,hs,rfl⟩
    rw [lineEnd_spec,ContinuousLinearEquiv.symm_apply_apply]
    have hs0 := (hspec s hs).1
    refine ⟨rfl,?_⟩
    change qlo ≤ limitQ η (terminal η s)-1 ∧
      ∀ i : Site, (if i ∈ pattern m then g (terminal η s) i ^ 2 else 0) =
        max (g (terminal η s) i) 0 ^ 2
    rw [(terminal_spec he hs0).2.2.1]
    exact ⟨(hspec s hs).2,compatible_terminal he hs0 m⟩
  obtain ⟨δ,hδ,hi,hq⟩ := frozen9_relative (η:=η) (M:=pattern m) hc hK hlo hlo' hd hT
  refine ⟨δ,hδ,hi,?_⟩
  intro s hs S hdist
  have hf := hq (lineEnd η s) (mem_image_of_mem _ hs) (coords 1 S) hdist
  rw [lineEnd_spec,ContinuousLinearEquiv.symm_apply_apply] at hf
  change (1-d)*(limitQ η (terminal η s)-1) ≤ _ at hf
  rw [(terminal_spec he (hspec s hs).1).2.2.1] at hf
  exact hf

#print axioms frozen9_on_ray


end MAIS.CoinLine.ParityChart
