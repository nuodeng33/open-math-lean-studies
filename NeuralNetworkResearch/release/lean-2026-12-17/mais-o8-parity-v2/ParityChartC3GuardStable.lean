import ParityChartC3Energy
import ParityChartC2Smooth

/-! # On the enlarged physical compact chart all non-tied guard signs are fixed.
Only the actual cut at a tied site can select a different mask. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

theorem gate_signed_terminal {η : ℝ} (hη : 0 < η) {s : ℝ} (hs : 0 < s) (i : Site)
    (hi : H i ≠ 0) :
    0 < (H i:ℝ)*g (terminal η s) i := by
  rw [terminal,ray_height]
  have hi' : (H i:ℝ) ≠ 0 := by exact_mod_cast hi
  have hh : 0 < s/√η/9924 := by positivity
  rw [show (H i:ℝ)*(s/√η/9924*(H i:ℝ)) = (s/√η/9924)*(H i:ℝ)^2 by ring]
  exact mul_pos hh (sq_pos_of_ne_zero hi')

theorem signed_zero_hidden (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3)
    (σ : ℝ) (y : ℝ × Plane) : (signedRow η b σ (0,y)).2=terminal η y.1 := by
  simp [signedRow]

theorem non_tied_sign_compact {η : ℝ} (hη : 0 < η)
    (b : OrthonormalBasis (Fin 3) ℝ E3) (m : Choice) {K : Set (ℝ × Plane)}
    (hK : IsCompact K) (hs : ∀ y ∈ K, 0 < y.1)
    (h1 : ∀ y ∈ K, rate η b m 1 (0,y) ≠ 0) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ y ∈ K, ∀ i : Site, H i ≠ 0 →
      (0 < g (signedRow η b 1 (r,y)).2 i ↔ 0 < H i) ∧
      (0 < g (signedRow η b (-1) (orthoStep η b m 1 (r,y))).2 i ↔ 0 < H i) := by
  have hsign (i : Site) (hi : H i ≠ 0) (u : ℝ)
      (h : 0 < (H i:ℝ)*u) : (0<u ↔ 0<H i) := by
    rcases mul_pos_iff.mp h with ⟨hp,hu⟩|⟨hn,hu⟩
    · exact iff_of_true hu (Int.cast_pos.mp hp)
    · exact iff_of_false hu.not_gt (Int.cast_lt_zero.mp hn).not_gt
  have hc (i : Site) : Continuous (fun v : Hidden3 => g v i) := by unfold g gate; fun_prop
  have hal (i : Site) : ∀ᶠ r in 𝓝 (0:ℝ), ∀ y ∈ K, H i ≠ 0 →
      (0 < g (signedRow η b 1 (r,y)).2 i ↔ 0 < H i) ∧
      (0 < g (signedRow η b (-1) (orthoStep η b m 1 (r,y))).2 i ↔ 0 < H i) := by
    apply hK.eventually_forall_of_forall_eventually
    intro y hy
    by_cases hi : H i=0
    · exact Eventually.of_forall (fun _ hn => False.elim (hn hi))
    let F₁ := fun z : Box => (H i:ℝ)*g (signedRow η b 1 z).2 i
    let F₂ := fun z : Box => (H i:ℝ)*g (signedRow η b (-1) (orthoStep η b m 1 z)).2 i
    have hF₁ : ContinuousAt F₁ (0,y) := (continuousAt_const.mul
      ((hc i).continuousAt.comp ((signedRow_cont η b 1).snd.continuousAt)))
    have hF₂ : ContinuousAt F₂ (0,y) :=
      (continuousAt_const.mul ((hc i).continuousAt.comp
        ((signedRow_cont η b (-1)).snd.continuousAt.comp
          (orthoStep_analytic η b m 1 (h1 y hy)).continuousAt)))
    have hP₁ : 0 < F₁ (0,y) := by
      change 0 < (H i:ℝ)*g (signedRow η b 1 (0,y)).2 i
      rw [signed_zero_hidden]
      exact gate_signed_terminal hη (hs y hy) i hi
    have hP₂ : 0 < F₂ (0,y) := by
      change 0 < (H i:ℝ)*g (signedRow η b (-1) (orthoStep η b m 1 (0,y))).2 i
      unfold orthoStep
      dsimp only
      simp only [zero_mul,zero_pow (Nat.succ_ne_zero _),add_zero]
      rw [signed_zero_hidden]
      exact gate_signed_terminal hη (hs y hy) i hi
    filter_upwards [tendsto_const_nhds.eventually_lt hF₁.tendsto hP₁,
        tendsto_const_nhds.eventually_lt hF₂.tendsto hP₂] with z ha hb
    exact fun _ => ⟨hsign i hi _ ha,hsign i hi _ hb⟩
  filter_upwards [Filter.eventually_all.mpr hal] with r h y hy i hi
  exact h i y hy hi

theorem mask_reduces_to_ties {U : Hidden3} {m : Choice}
    (hreg : ∀ i : Site, H i ≠ 0 → (0 < g U i ↔ 0 < H i)) :
    live L U=pattern m ↔ ∀ i : Site, H i=0 → (0 < g U i ↔ m (c i) (p i)=true) := by
  rw [Finset.ext_iff]
  constructor
  · intro hh i hi
    have h := hh i
    rw [mem_live,pattern_iff,hi] at h
    simpa using h
  · intro hh i
    rw [mem_live,pattern_iff]
    by_cases hi : H i=0
    · simpa [hi] using hh i hi
    · simpa [hi] using hreg i hi

#print axioms non_tied_sign_compact
#print axioms mask_reduces_to_ties


end MAIS.CoinLine.ParityChart
