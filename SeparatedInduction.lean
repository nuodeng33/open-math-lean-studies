module

public import CertifiedQuadrant
public import OrdinaryBase

@[expose] public section

/-! Assemble the actual separated-node induction, preserving increasing
integer nodes, all proper principal minors, and positive-scale rigidity. -/
open Matrix Polynomial Filter Topology

namespace IE28
noncomputable section

structure SeparatedOrdinary (m : ℕ) [NeZero m] where
  x : Fin m → ℝ
  increasing : StrictMono x
  first : x 0 = 0
  integers : ∀ i, ∃ a : ℕ, x i = a
  minors : ∀ s : Set (Fin m), s.Nonempty → s ≠ Set.univ →
    principalMinor (ordinaryL x) s ≠ 0
  rigid : ∀ d : Fin m → ℝ, (∀ i, 0 < d i) →
    (diagonal d * ordinaryL x).charpoly = X ^ Fintype.card (Fin m) → ∃ a, ∀ i, d i = a

theorem separatedBase : Nonempty (SeparatedOrdinary 2) := by
  refine ⟨⟨fun i => (i.val : ℝ), ?_,(by norm_num),(fun i => ⟨i.val,rfl⟩),L_two_base.1,L_two_base.2⟩⟩
  intro i j h
  change (i.val : ℝ) < (j.val : ℝ)
  exact_mod_cast (show i.val < j.val from h)

theorem separatedAppend {n : ℕ} (hn : 0 < n) (S : QuadrantCertificate n)
    (C : SeparatedOrdinary (n+1)) : Nonempty (SeparatedOrdinary (n+2)) := by
  let t : ℕ → ℝ := fun k => 1/((k:ℝ)+1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have htpos (k : ℕ) : 0 < t k := by positivity
  have ht' : Tendsto t atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall htpos⟩
  have htn : Tendsto t atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall (fun k => (htpos k).ne')⟩
  have hR := ht'.eventually (physical_far_rigidity_checked hn S C.x C.increasing.injective
    C.first C.minors C.rigid)
  have hM := htn.eventually (L_distant_proper_minors C.x C.increasing.injective C.minors)
  have hGt : ∀ᶠ k : ℕ in atTop, C.x (Fin.last n) < (k:ℝ)+1 :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop _)
    |>.mono (fun _ h => h.trans (lt_add_one _))
  obtain ⟨k,hR,hM,hGt⟩ := (hR.and (hM.and hGt)).exists
  let e : Fin (n+2) ≃ Fin (n+1) ⊕ Unit := (confluentIndex (n+1)).symm
  let X' := distantNodes C.x (t k)
  let x := X' ∘ e
  have htval : (t k)⁻¹ = (k:ℝ)+1 := by simp [t]
  have hx (i : Fin (n+1) ⊕ Unit) : x ((confluentIndex (n+1)) i) = X' i :=
    by simp [x,e]
  refine ⟨⟨x,?_,?_,?_,?_,?_⟩⟩
  · intro i j hij
    obtain ⟨i,rfl⟩ := (confluentIndex (n+1)).surjective i
    obtain ⟨j,rfl⟩ := (confluentIndex (n+1)).surjective j
    rw [hx,hx]
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        apply C.increasing
        change i.val < j.val
        rw [Fin.lt_def,confluentIndex_left,confluentIndex_left] at hij
        exact hij
      | inr j =>
        change C.x i < (t k)⁻¹
        rw [htval]
        exact (C.increasing.monotone (Fin.le_last i)).trans_lt hGt
    | inr i =>
      cases j with
      | inl j =>
        simp only [Fin.lt_def,confluentIndex_right,confluentIndex_left] at hij
        have H := j.isLt
        omega
      | inr j =>
        exact (lt_irrefl _ hij).elim
  · have hz : (0 : Fin (n+2)) = confluentIndex (n+1) (.inl 0) := rfl
    rw [hz,hx]
    exact C.first
  · intro i
    obtain ⟨i,rfl⟩ := (confluentIndex (n+1)).surjective i
    rw [hx]
    cases i with
    | inl i => exact C.integers i
    | inr i => exact ⟨k+1, by change (t k)⁻¹ = _; rw [htval]; norm_num⟩
  · intro s hs hneq
    let a : Set (Fin (n+1) ⊕ Unit) := e.symm ⁻¹' s
    have he : e ⁻¹' a = s := by simp [a,Set.preimage_preimage]
    have hne : a.Nonempty := by obtain ⟨i,hi⟩ := hs; exact ⟨e i,by simpa [a] using hi⟩
    have hprop : a ≠ Set.univ := by
      intro ha
      exact hneq (by rw [← he,ha,Set.preimage_univ])
    rw [show ordinaryL x = (ordinaryL X').submatrix e e from ordinaryL_equiv X' e,← he,
      principalMinor_equiv]
    exact hM a hne hprop
  · intro d hd hchar
    let w := d ∘ e.symm
    let u : Fin (n+1) → ℝ := fun i => w (.inl i)
    let v := w (.inr ())
    have hw : distantWeights u v = w := by
      funext i
      cases i with
      | inl i => rfl
      | inr i => cases i; rfl
    have hmat : diagonal d * ordinaryL x =
        reindex e.symm e.symm (diagonal w * ordinaryL X') := by
      ext i j : 1
      simp [Matrix.diagonal_mul, Matrix.reindex_apply,Matrix.submatrix_apply,ordinaryL_equiv X' e,x,w]
    have hW : (diagonal (distantWeights u v) * ordinaryL X').charpoly =
        Polynomial.X ^ Fintype.card (Fin (n+1) ⊕ Unit) := by
      rw [hmat, Matrix.charpoly_reindex, Fintype.card_congr e] at hchar
      rw [hw]
      exact hchar
    obtain ⟨hu,hv⟩ := hR u v (fun i => hd _) (hd _) hW
    refine ⟨u 0,fun i => ?_⟩
    obtain ⟨i,rfl⟩ := e.symm.surjective i
    cases i with
    | inl i => exact hu i
    | inr i => cases i; exact hv

#print axioms IE28.separatedAppend

end
end IE28
