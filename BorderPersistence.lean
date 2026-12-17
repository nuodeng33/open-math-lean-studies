module

public import BorderMinors

@[expose] public section

/-! Persistence for the actual, unnormalized distant L and K matrices.
The old-full minor of L is singular in the normalized chart at t=0.
It is handled exactly by ordinary differentiation cofactors, not continuity. -/
open Matrix Filter Topology
open scoped BigOperators

namespace IE28
noncomputable section

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

theorem principalMinor_equiv (A : Matrix ι ι ℝ) (e : α ≃ ι) (s : Set ι) :
    principalMinor (A.submatrix e e) (e ⁻¹' s) = principalMinor A s := by
  classical
  unfold principalMinor
  let es : (e ⁻¹' s : Set α) ≃ s := e.subtypeEquiv (fun _ => Iff.rfl)
  exact Matrix.det_submatrix_equiv_self es (A.submatrix Subtype.val Subtype.val)

theorem ordinaryL_equiv (c : ι → ℝ) (e : α ≃ ι) :
    ordinaryL (c ∘ e) = (ordinaryL c).submatrix e e := by
  ext i j
  by_cases h : i = j
  · subst j
    rw [ordinaryL_diag_all, Matrix.submatrix_apply, ordinaryL_diag_all]
    exact e.sum_comp (fun k : ι => (c (e i) - c k)⁻¹)
  · simp [ordinaryL, Matrix.submatrix_apply, h, e.injective.ne h]

theorem ordinaryL_maximal_minor (c : ι → ℝ) (hc : Function.Injective c) (i : ι) :
    principalMinor (ordinaryL c) {j | j ≠ i} ≠ 0 := by
  classical
  haveI : Nonempty ι := ⟨i⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (show Fintype.card ι ≠ 0 from Fintype.card_ne_zero)
  let e : Fin (n+1) ≃ ι := (Fintype.equivFinOfCardEq hn).symm
  let s : Set ι := {j | j ≠ i}
  have he : e ⁻¹' s = {j | j ≠ e.symm i} := by
    ext j
    simp only [s, Set.mem_preimage, Set.mem_setOf_eq]
    constructor <;> intro h heq <;> apply h
    · rw [heq, Equiv.apply_symm_apply]
    · apply e.injective
      simpa only [Equiv.apply_symm_apply] using heq
  have H := principalMinor_equiv (ordinaryL c) e s
  rw [← ordinaryL_equiv, he] at H
  rw [← H]
  exact ordinaryL_compl_singleton_minor (c ∘ e) (hc.comp e.injective) (e.symm i)

omit [Fintype ι] [DecidableEq ι] in
theorem distantNodes_injective (c : ι → ℝ) (hc : Function.Injective c)
    {t : ℝ} (ht : t ≠ 0) (hv : ∀ i, 1-t*c i ≠ 0) :
    Function.Injective (distantNodes c t) := by
  intro i j h
  cases i with
  | inl i =>
    cases j with
    | inl j => exact congrArg Sum.inl (hc h)
    | inr j =>
      change c i = t⁻¹ at h
      exact (hv i (by rw [h, mul_inv_cancel₀ ht, sub_self])).elim
  | inr i =>
    cases j with
    | inl j =>
      change t⁻¹ = c j at h
      exact (hv j (by rw [← h, mul_inv_cancel₀ ht, sub_self])).elim
    | inr j => exact congrArg Sum.inr (Subsingleton.elim _ _)

omit [DecidableEq ι] in
theorem eventually_distant_guards (c : ι → ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 1-t*c i ≠ 0 := by
  rw [eventually_all]
  intro i
  apply ContinuousAt.eventually_ne (g := fun t : ℝ => 1-t*c i)
  · exact continuousAt_const.sub (continuousAt_id.mul continuousAt_const)
  · simp

omit [Fintype ι] [DecidableEq ι] in
private theorem last_of_old_full {s : Set (ι ⊕ Unit)}
    (hs : s ≠ Set.univ) (ho : oldSlice s = Set.univ) :
    s = {j | j ≠ Sum.inr ()} := by
  have hl (i : ι) : Sum.inl i ∈ s := by
    change i ∈ oldSlice s
    rw [ho]
    exact Set.mem_univ _
  have hr : Sum.inr () ∉ s := by
    intro hh
    apply hs
    apply Set.eq_univ_of_forall
    intro i
    cases i with
    | inl i => exact hl i
    | inr i => cases i; exact hh
  ext i
  cases i with
  | inl i => simp [hl i]
  | inr i => cases i; simp [hr]

theorem nonzero_principal_diagonal (A : Matrix ι ι ℝ) (d : ι → ℝ) (s : Set ι)
    (hd : ∀ i, d i ≠ 0) (ha : principalMinor A s ≠ 0) :
    principalMinor (diagonal d * A) s ≠ 0 := by
  rw [diagonal_principal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => hd i.val)) ha

theorem K_distant_full_minors (c : ι → ℝ)
    (h : ∀ s : Set ι, s.Nonempty → principalMinor (physicalK c) s ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ s : Set (ι ⊕ Unit),
      principalMinor (physicalK (distantNodes c t)) s ≠ 0 := by
  have he : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  filter_upwards [he, (eventually_distant_guards c).filter_mono nhdsWithin_le_nhds,
    (eventually_K_border_full_minors c h).filter_mono nhdsWithin_le_nhds] with t ht hg hm
  intro s
  rw [physical_distantBlock c ht hg]
  refine nonzero_principal_diagonal _ _ _ (fun i => ?_) (hm s)
  cases i <;> simp [distantWeights, ht]

theorem L_distant_proper_minors [Nonempty ι] (c : ι → ℝ) (hc : Function.Injective c)
    (h : ∀ s : Set ι, s.Nonempty → s ≠ Set.univ → principalMinor (ordinaryL c) s ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ s : Set (ι ⊕ Unit), s.Nonempty → s ≠ Set.univ →
      principalMinor (ordinaryL (distantNodes c t)) s ≠ 0 := by
  classical
  have he : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  rw [eventually_all]
  intro s
  by_cases hall : oldSlice s = Set.univ
  · filter_upwards [he, (eventually_distant_guards c).filter_mono nhdsWithin_le_nhds] with t ht hg
    intro _ hs
    rw [last_of_old_full hs hall]
    exact ordinaryL_maximal_minor _ (distantNodes_injective c hc ht hg) _
  · have ha : principalMinor (ordinaryL c) (oldSlice s) ≠ 0 := by
      by_cases hs : (oldSlice s).Nonempty
      · exact h _ hs hall
      · rw [Set.not_nonempty_iff_eq_empty.mp hs, principalMinor_empty]
        exact one_ne_zero
    have hn : (0 : ℝ) + Fintype.card ι ≠ 0 := by
      exact ne_of_gt (by simpa using (Nat.cast_pos.mpr (Fintype.card_pos (α := ι)) : (0 : ℝ) < Fintype.card ι))
    filter_upwards [he, (eventually_distant_guards c).filter_mono nhdsWithin_le_nhds,
      (eventually_distant_minor (ordinaryL c) c 0 s ha hn).filter_mono nhdsWithin_le_nhds]
      with t ht hg hm
    intro _ _
    rw [ordinary_distantBlock c ht hg]
    refine nonzero_principal_diagonal _ _ _ (fun i => ?_) hm
    cases i <;> simp [distantWeights, ht]

#print axioms IE28.K_distant_full_minors
#print axioms IE28.L_distant_proper_minors

end
end IE28
