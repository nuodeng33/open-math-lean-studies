module

public import KBorderLimit
public import NodeScaling
public import ConfluentPivotMatrix

@[expose] public section

/-! Relabeling and positive rescaling of the true physical K give an
ordered normalized chamber point without changing solution existence or
minor nonvanishing. -/
open Matrix Polynomial Filter Topology
open scoped BigOperators

namespace IE28
noncomputable section

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

theorem physicalK_equiv (c : ι → ℝ) (e : α ≃ ι) :
    physicalK (c ∘ e) = (physicalK c).submatrix e e := by
  unfold physicalK
  rw [ordinaryL_equiv]
  ext i j : 1
  by_cases h : i=j
  · subst j
    simp [Matrix.add_apply,Matrix.submatrix_apply]
  · simp [Matrix.add_apply,Matrix.submatrix_apply,h,e.injective.ne h]

theorem oneSpectrum_weighted_equiv (c : ι → ℝ) (d : α → ℝ) (e : α ≃ ι) :
    oneSpectrum (diagonal d*physicalK (c ∘ e)) ↔
      oneSpectrum (diagonal (d ∘ e.symm)*physicalK c) := by
  have H : diagonal d*physicalK (c ∘ e) =
      reindex e.symm e.symm (diagonal (d ∘ e.symm)*physicalK c) := by
    ext i j : 1
    simp [physicalK_equiv,Matrix.diagonal_mul,Matrix.reindex_apply,Matrix.submatrix_apply]
  unfold oneSpectrum
  rw [H,Matrix.charpoly_reindex,Fintype.card_congr e]

theorem K_scale_nonzero_minors (c : ι → ℝ) (r : ℝ) (hr : r ≠ 0)
    (h : ∀ s : Set ι, s.Nonempty → principalMinor (physicalK c) s ≠ 0) :
    ∀ s : Set ι, s.Nonempty → principalMinor (physicalK (fun i => r*c i)) s ≠ 0 := by
  classical
  intro s hs
  rw [physicalK_scale]
  have H := h s hs
  unfold principalMinor at H ⊢
  change (r⁻¹ • (physicalK c).submatrix (Subtype.val : s → ι) Subtype.val).det ≠ 0
  rw [Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hr)) H

theorem K_equiv_nonzero_minors (c : ι → ℝ) (e : α ≃ ι)
    (h : ∀ s : Set ι, s.Nonempty → principalMinor (physicalK c) s ≠ 0) :
    ∀ s : Set α, s.Nonempty → principalMinor (physicalK (c ∘ e)) s ≠ 0 := by
  intro s hs
  let a : Set ι := e.symm ⁻¹' s
  have he : e ⁻¹' a = s := by simp [a,Set.preimage_preimage]
  have hn : a.Nonempty := by obtain ⟨i,hi⟩ := hs; exact ⟨e i,by simpa [a] using hi⟩
  rw [physicalK_equiv,← he,principalMinor_equiv]
  exact h a hn

set_option maxHeartbeats 800000 in
theorem K_normalized_append {m : ℕ} (c : Fin m → ℝ) (t : ℝ) (ht : 0<t)
    (hc : StrictMono c) (hp : ∀ i, 0 < c i) (htc : ∀ i, t*c i < 1)
    (hm : ∀ s : Set (Fin m ⊕ Unit), s.Nonempty → principalMinor (physicalK (distantNodes c t)) s ≠ 0)
    (hno : ∀ p : (Fin m ⊕ Unit) → ℝ, (∀ i,0 < p i) →
      ¬ oneSpectrum (diagonal p * physicalK (distantNodes c t))) :
    ∃ c₀ : NormalizedChamber m,
      (∀ s : Set (Fin (m+1)), s.Nonempty → principalMinor (physicalK c₀.val) s ≠ 0) ∧
      ∀ d : Fin (m+1) → ℝ, (∀ i,0<d i) → ¬ oneSpectrum (diagonal d*physicalK c₀.val) := by
  let e := (confluentIndex m).symm
  let u : Fin m ⊕ Unit → ℝ := distantNodes c t
  let q : Fin m ⊕ Unit → ℝ := fun i => t*u i
  let x : Fin (m+1) → ℝ := q ∘ e
  have hx (i : Fin m ⊕ Unit) : x (confluentIndex m i) = t*u i := by simp [x,q,e]
  have hxu (i : Fin m) : x (confluentIndex m (.inl i)) = t*c i := hx (.inl i)
  have hxl : x (confluentIndex m (.inr ())) = 1 := by rw [hx]; exact mul_inv_cancel₀ ht.ne'
  have hlast : confluentIndex m (.inr ()) = Fin.last m := Fin.ext (confluentIndex_right ())
  have hmono : StrictMono x := by
    intro i j hij
    obtain ⟨i,rfl⟩ := (confluentIndex m).surjective i
    obtain ⟨j,rfl⟩ := (confluentIndex m).surjective j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        rw [hxu,hxu]
        apply mul_lt_mul_of_pos_left _ ht
        apply hc
        simpa only [Fin.lt_def,confluentIndex_left] using hij
      | inr j =>
        cases j
        rw [hxu,hxl]
        exact htc i
    | inr i =>
      cases j with
      | inl j =>
        simp only [Fin.lt_def,confluentIndex_right,confluentIndex_left] at hij
        omega
      | inr j =>
        cases i
        cases j
        exact (lt_irrefl _ hij).elim
  have hpos (i : Fin (m+1)) : 0 < x i := by
    obtain ⟨i,rfl⟩ := (confluentIndex m).surjective i
    cases i with
    | inl i => rw [hxu]; exact mul_pos ht (hp i)
    | inr i => cases i; rw [hxl]; exact one_pos
  have hex : x (Fin.last m) = 1 := by rw [← hlast,hxl]
  let c₀ : NormalizedChamber m := ⟨x,hmono,hpos,hex⟩
  have hM : ∀ s : Set (Fin (m+1)), s.Nonempty → principalMinor (physicalK x) s ≠ 0 := by
    change ∀ s : Set (Fin (m+1)), s.Nonempty → principalMinor (physicalK (q ∘ e)) s ≠ 0
    exact K_equiv_nonzero_minors q e (K_scale_nonzero_minors u t ht.ne' hm)
  refine ⟨c₀,hM,?_⟩
  intro d hd hs
  have hs' : oneSpectrum (diagonal d * physicalK (q ∘ e)) := hs
  have H := (oneSpectrum_weighted_equiv q d e).mp hs'
  let p : Fin m ⊕ Unit → ℝ := fun i => (d ∘ e.symm) i / t
  have hp (i : Fin m ⊕ Unit) : 0 < p i := div_pos (hd _) ht
  have hq : t⁻¹ • (d ∘ e.symm) = p := by
    funext i
    change t⁻¹ * (d ∘ e.symm) i = (d ∘ e.symm) i / t
    rw [div_eq_mul_inv,mul_comm]
  have heq : diagonal (d ∘ e.symm)*physicalK q = diagonal p*physicalK u := by
    dsimp only [q]
    rw [physicalK_scale,Matrix.mul_smul,← Matrix.smul_mul,← Matrix.diagonal_smul,hq]
  rw [heq] at H
  exact hno p hp H


theorem eventually_normalizing_distant {m : ℕ} (c : Fin m → ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (∀ i, t*c i < 1) := by
  rw [eventually_all]
  intro i
  have h : Tendsto (fun x : ℝ => x*c i) (𝓝 (0:ℝ)) (𝓝 0) := by
    have H : ContinuousAt (fun x : ℝ => x*c i) 0 := continuousAt_id.mul continuousAt_const
    simpa only [zero_mul] using H.tendsto
  exact (h.eventually (eventually_lt_nhds one_pos)).filter_mono nhdsWithin_le_nhds

#print axioms IE28.K_normalized_append

end
end IE28
