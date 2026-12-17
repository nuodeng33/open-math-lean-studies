module

public import Batteries.Tactic.OpenPrivate
public import O5ExponentialFinite
public import MAISSelectionFace
public import MAISSelectionEnergy
public import MAISSelectionFaceTaylor
public import MAISSelectionNonzeroLimit

@[expose] public section

open MAIS.SelectionEnergy (firstWeight secondWeight)

/-! The two finite cancellations in the original ReLU exponential proof:
gate signs of a retained finite parameter expansion, and the centered
logit output with all equal exponents collected. -/
open Filter Finset
open scoped Topology
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionFace
open MAIS.SelectionFaceTaylor MAIS.SelectionTaylorRemainder MAIS.SelectionNonzeroLimit

namespace MAIS.O5Exponential
noncomputable section
variable {A E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem modeSum_map (B : E →L[ℝ] F) (S : Finset A) (r : A → ℝ) (c : A → E) (t : ℝ) :
    B (modeSum S r c t) = modeSum S r (fun i => B (c i)) t := by
  simp [modeSum]

theorem modeSum_bilinear {D : Type*} (B : E →L[ℝ] F →L[ℝ] H)
    (S : Finset A) (T : Finset D) (r : A → ℝ) (q : D → ℝ) (c : A → E) (d : D → F) (t : ℝ) :
    B (modeSum S r c t) (modeSum T q d t) =
      modeSum (S ×ˢ T) (fun ij => r ij.1 + q ij.2) (fun ij => B (c ij.1) (d ij.2)) t := by
  simp only [modeSum, map_sum, sum_apply, map_smul, smul_apply,
    Finset.sum_product]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [smul_smul, add_mul, Real.exp_add, mul_comm]

variable {I G : Type} [Group G] [Fintype G] [Fintype I]

private def gateCLM (i : I) (a b : G) : Params I G →L[ℝ] ℝ :=
  firstWeight i a + secondWeight i b

omit [Group G] [Fintype G] [Fintype I] in
private theorem gateCLM_apply (i : I) (a b : G) (v : Params I G) :
    gateCLM i a b v = gate v i a b := rfl

set_option linter.unusedSectionVars false in
/-- A finite retained parameter expansion either resolves a gate with a
fixed strict sign (shared by the actual path), or the gate is entirely
determined by the current residual. This also records the sign on the
approximation itself for the output calculation. -/
theorem gate_prefix_dichotomy (S : Finset A) (r : A → ℝ) (c : A → Params I G)
    (y : ℝ → Params I G) (last : ℝ) (hr : ∀ i ∈ S, last ≤ r i)
    (hy : Tendsto (fun t => Real.exp (-last * t) • y t) atTop (𝓝 0))
    (i : I) (a b : G) :
    (∀ t, gate (modeSum S r c t) i a b = 0 ∧
           gate (modeSum S r c t + y t) i a b = gate (y t) i a b) ∨
    (∀ᶠ t in atTop, 0 < gate (modeSum S r c t) i a b ∧
                          0 < gate (modeSum S r c t + y t) i a b) ∨
    (∀ᶠ t in atTop, gate (modeSum S r c t) i a b < 0 ∧
                          gate (modeSum S r c t + y t) i a b < 0) := by
  classical
  let D := gateCLM i a b
  have hP (t : ℝ) : gate (modeSum S r c t) i a b = modeSum S r (fun j => D (c j)) t :=
    modeSum_map D S r c t
  have hadd (t : ℝ) : gate (modeSum S r c t + y t) i a b =
      gate (modeSum S r c t) i a b + gate (y t) i a b := D.map_add _ _
  rcases modeSum_leading S r (fun j => D (c j)) with hz | ⟨a0,ha0,w,hw,hwlim⟩
  · exact Or.inl (fun t => by simp [hP t, hz, hadd t])
  have hle : last ≤ a0 := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha0
    exact hr j hj
  have hy' : Tendsto (fun t => Real.exp (-a0 * t) • y t) atTop (𝓝 0) :=
    rescale_zero_of_exponent_le hle y hy
  have hyD := (D.continuous.tendsto 0).comp hy'
  have he : Tendsto (fun t => Real.exp (-a0 * t) * gate (y t) i a b) atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_smul, map_zero, smul_eq_mul, D, gateCLM_apply] using hyD
  have hP' : Tendsto (fun t => Real.exp (-a0 * t) * gate (modeSum S r c t) i a b) atTop (𝓝 w) := by
    simpa only [hP, smul_eq_mul] using hwlim
  have hTot : Tendsto (fun t => Real.exp (-a0 * t) * gate (modeSum S r c t + y t) i a b)
      atTop (𝓝 w) := by
    simpa only [hadd, mul_add, add_zero] using hP'.add he
  rcases lt_or_gt_of_ne hw with hn | hp
  · right; right
    filter_upwards [hP'.eventually_lt_const hn, hTot.eventually_lt_const hn] with t h₁ h₂
    exact ⟨neg_of_mul_neg_right h₁ (Real.exp_pos _).le, neg_of_mul_neg_right h₂ (Real.exp_pos _).le⟩
  · right; left
    filter_upwards [hP'.eventually_const_lt hp, hTot.eventually_const_lt hp] with t h₁ h₂
    exact ⟨pos_of_mul_pos_right h₁ (Real.exp_pos _).le, pos_of_mul_pos_right h₂ (Real.exp_pos _).le⟩

set_option linter.unusedSectionVars false in
/-- Fixed centered logits of the actual original prefix equal a finite sum
of pairwise mode products. Coincident rates need not be distinct. -/
theorem centered_actual_modeSum (S : Finset A) (r : A → ℝ) (c : A → Params I G)
    (b : GateMask I G) (h : ∀ᶠ t in atTop, ClosedAt b (modeSum S r c t)) :
    (∀ᶠ t in atTop, centeredLogits (modeSum S r c t) = 0) ∨
      ∃ a ∈ ((S ×ˢ S).image (fun ij => r ij.1 + r ij.2)), ∃ w : Tensor G,
        w ≠ 0 ∧ Tendsto (fun t => Real.exp (-a * t) • centeredLogits (modeSum S r c t)) atTop (𝓝 w) := by
  let B := centeredBilinear b
  let coeff (ij : A × A) := B (c ij.1) (c ij.2)
  have hFin : (fun t => centeredLogits (modeSum S r c t)) =ᶠ[atTop]
      modeSum (S ×ˢ S) (fun ij => r ij.1 + r ij.2) coeff := by
    filter_upwards [h] with t ht
    rw [← modeSum_bilinear B S S r r c c t]
    exact (centeredBilinear_agrees b _ ht).symm
  rcases modeSum_leading (S ×ˢ S) (fun ij => r ij.1 + r ij.2) coeff with hz | ⟨a,ha,w,hw,hlim⟩
  · left
    filter_upwards [hFin] with t ht
    simpa only [hz, Pi.zero_apply] using ht
  · right
    refine ⟨a,ha,w,hw,hlim.congr' ?_⟩
    filter_upwards [hFin] with t ht
    rw [ht]

#print axioms gate_prefix_dichotomy
#print axioms centered_actual_modeSum
end
end MAIS.O5Exponential
