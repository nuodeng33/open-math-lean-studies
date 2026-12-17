module

public import SeparatedInduction

@[expose] public section

/-! The compression limit of §3 in the genuine physical K matrix.
All proper nonempty minors survive, while the entire determinant is
handled separately by the exact Euler differentiation chart. -/
open Matrix Filter Topology

namespace IE28
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def compressedNodes (x : ι → ℝ) (δ : ℝ) : ι → ℝ := fun i => 1+δ*x i

def compressedK (x : ι → ℝ) (δ : ℝ) : Matrix ι ι ℝ :=
  ordinaryL x + diagonal (fun i => δ/(compressedNodes x δ i))

theorem ordinaryL_translate (x : ι → ℝ) (a : ℝ) :
    ordinaryL (fun i => a+x i) = ordinaryL x := by
  ext i j : 1
  by_cases h : i = j
  · subst j
    rw [ordinaryL_diag_all,ordinaryL_diag_all]
    apply Finset.sum_congr rfl
    intro k _
    rw [show a+x i-(a+x k) = x i-x k by ring]
  · rw [ordinaryL,ordinaryL,if_neg h,if_neg h]
    rw [show a+x i-(a+x j) = x i-x j by ring]

theorem K_compression_identity (x : ι → ℝ) {δ : ℝ} (hδ : δ ≠ 0) :
    δ • physicalK (compressedNodes x δ) = compressedK x δ := by
  unfold physicalK compressedK
  rw [show ordinaryL (compressedNodes x δ) = ordinaryL (fun i => δ*x i) from
    ordinaryL_translate _ 1,ordinaryL_scale,smul_add,smul_smul,mul_inv_cancel₀ hδ,one_smul,
    ← Matrix.diagonal_smul]
  congr 2

theorem compressedK_tendsto (x : ι → ℝ) :
    Tendsto (compressedK x) (𝓝 0) (𝓝 (ordinaryL x)) := by
  have h (i : ι) : ContinuousAt (fun δ : ℝ => δ/compressedNodes x δ i) 0 :=
    continuousAt_id.div (by unfold compressedNodes; fun_prop) (by simp [compressedNodes])
  have hC : ContinuousAt (compressedK x) 0 := by
    apply continuousAt_const.add
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    by_cases e : i = j
    · subst j
      simpa only [Matrix.diagonal_apply_eq] using h i
    · simpa only [Matrix.diagonal_apply_ne _ e] using
        (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) 0)
  simpa [compressedK] using hC.tendsto

omit [DecidableEq ι] in
theorem compressedNodes_positive (x : ι → ℝ) :
    ∀ᶠ δ : ℝ in 𝓝 0, ∀ i, 0 < compressedNodes x δ i := by
  rw [eventually_all]
  intro i
  have H : ContinuousAt (fun δ : ℝ => compressedNodes x δ i) 0 := by
    unfold compressedNodes
    fun_prop
  exact H.tendsto.eventually (by simpa [compressedNodes] using
    (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)))

theorem compressedK_proper_minors (x : ι → ℝ)
    (h : ∀ s : Set ι, s.Nonempty → s ≠ Set.univ → principalMinor (ordinaryL x) s ≠ 0) :
    ∀ᶠ δ : ℝ in 𝓝[≠] 0, ∀ s : Set ι, s.Nonempty → s ≠ Set.univ →
      principalMinor (physicalK (compressedNodes x δ)) s ≠ 0 := by
  classical
  rw [eventually_all]
  intro s
  by_cases hs : s.Nonempty ∧ s ≠ Set.univ
  · have hm : Tendsto (fun δ => principalMinor (compressedK x δ) s) (𝓝 0)
        (𝓝 (principalMinor (ordinaryL x) s)) := by
      have HH : Continuous (fun B : Matrix ι ι ℝ => principalMinor B s) := by
        unfold principalMinor
        fun_prop
      exact HH.continuousAt.tendsto.comp (compressedK_tendsto x)
    have H := hm.eventually (eventually_ne_nhds (h s hs.1 hs.2))
    filter_upwards [H.filter_mono nhdsWithin_le_nhds,
      (self_mem_nhdsWithin : ∀ᶠ δ : ℝ in 𝓝[≠] 0, δ ≠ 0)] with δ h₁ hδ
    intro _ _ hz
    apply h₁
    rw [← K_compression_identity x hδ]
    unfold principalMinor at hz ⊢
    change (δ • (physicalK (compressedNodes x δ)).submatrix (Subtype.val : s → ι) Subtype.val).det = 0
    rw [Matrix.det_smul,hz,mul_zero]
  · exact Eventually.of_forall (fun δ h₁ h₂ => (hs ⟨h₁,h₂⟩).elim)

#print axioms IE28.K_compression_identity
#print axioms IE28.compressedK_proper_minors

end
end IE28
