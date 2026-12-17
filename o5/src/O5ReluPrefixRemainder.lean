module

public import O5ReluResidualFan

@[expose] public section

/-! The original centered tensor has a cancellation-sensitive prefix
estimate. The two physical points share the same frozen formula even if
the actual trajectory changes mask infinitely often. -/
open Filter Finset Set
open scoped Topology NNReal
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionFace MAIS.SelectionNonzeroLimit
open MAIS.SelectionFaceTaylor
namespace MAIS.O5Exponential
noncomputable section
variable {A : Type*} {I G : Type} [Group G] [Fintype G] [Fintype I]

omit [Group G] [Fintype G] [Fintype I] in
theorem prefix_compatible_residualMask (s : GateStatus I G) (p y : Params I G)
    (h : ClosedAt (fun i a b => (s i a b).getD true) p)
    (hnone : ∀ i a b, s i a b = none → gate p i a b = 0) :
    ClosedAt (residualMask s y) p := by
  intro i a b
  have hh := h i a b
  change (if (s i a b).getD (maskAt y i a b) then 0 ≤ gate p i a b else gate p i a b ≤ 0)
  change (if (s i a b).getD true then 0 ≤ gate p i a b else gate p i a b ≤ 0) at hh
  cases hm : s i a b with
  | none => simp [hnone i a b hm]
  | some z => simpa [hm] using hh

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]

theorem quadratic_norm_sub_le (B : E →L[ℝ] E →L[ℝ] F) (p q : E) :
    ‖B p p - B q q‖ ≤ ‖B‖ * (‖p‖ + ‖q‖) * ‖p-q‖ := by
  have h := (B (p-q)).le_opNorm p
  have hp := mul_le_mul_of_nonneg_right (B.le_opNorm (p-q)) (norm_nonneg p)
  have h' := (B q).le_opNorm (p-q)
  have hq := mul_le_mul_of_nonneg_right (B.le_opNorm q) (norm_nonneg (p-q))
  have hid : B p p - B q q = B (p-q) p + B q (p-q) := by
    simp only [map_sub, ContinuousLinearMap.sub_apply]
    abel
  rw [hid]
  refine (norm_add_le _ _).trans ((add_le_add (h.trans hp) (h'.trans hq)).trans ?_)
  exact le_of_eq (by ring)

def centeredLip (I G : Type) [Fintype I] [Fintype G] : ℝ≥0 := by
  classical
  exact Finset.univ.sup (fun b : GateMask I G => ‖centeredBilinear b‖₊)

omit [Group G] in
theorem centeredLip_bound (b : GateMask I G) :
    ‖centeredBilinear b‖ ≤ (centeredLip I G : ℝ) := by
  classical
  unfold centeredLip
  exact_mod_cast Finset.le_sup (f := fun b : GateMask I G => ‖centeredBilinear b‖₊) (Finset.mem_univ b)

/-- Uniform along the original finite-prefix/residual pair. The bound uses
the actual finite table norms, not the number of noncancelled neurons. -/
theorem physical_output_remainder (S : Finset A) (r : A → ℝ) (c : A → Params I G)
    (y : ℝ → Params I G) (last : ℝ) (hr : ∀ i ∈ S, last ≤ r i)
    (hy : Tendsto (fun t => Real.exp (-last * t) • y t) atTop (𝓝 0)) :
    let P := modeSum S r c
    let K := centeredLip I G
    ∀ᶠ t in atTop, ‖centeredLogits (P t + y t) - centeredLogits (P t)‖ ≤
      (K:ℝ) * (‖P t + y t‖ + ‖P t‖) * ‖y t‖ := by
  classical
  dsimp only
  obtain ⟨s,hs,ht⟩ := physical_residual_fan S r c y last hr hy
  filter_upwards [ht] with t ⟨hprefix,hmask,_⟩
  let p := modeSum S r c t
  let b := residualMask s (y t)
  have hp : ClosedAt b p := prefix_compatible_residualMask s p (y t) hprefix (fun i a d => hs i a d t)
  have hpy : ClosedAt b (p + y t) := by
    change ClosedAt (residualMask s (y t)) (modeSum S r c t + y t)
    rw [← hmask]
    exact closedAt_maskAt _
  have h₁ : centeredLogits p = centeredBilinear b p p :=
    (centeredBilinear_agrees b p hp).symm
  have h₂ : centeredLogits (p+y t) = centeredBilinear b (p+y t) (p+y t) :=
    (centeredBilinear_agrees b (p+y t) hpy).symm
  change ‖centeredLogits (p+y t) - centeredLogits p‖ ≤ _
  rw [h₁,h₂]
  change ‖centeredBilinear b (p+y t) (p+y t) - centeredBilinear b p p‖ ≤
    (centeredLip I G : ℝ) * (‖p+y t‖+‖p‖) * ‖y t‖
  have hK := centeredLip_bound b
  apply (quadratic_norm_sub_le (centeredBilinear b) (p+y t) p).trans
  rw [show p + y t - p = y t by abel]
  gcongr

#print axioms physical_output_remainder
end
end MAIS.O5Exponential
