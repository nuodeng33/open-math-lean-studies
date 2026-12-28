module

public import StructureCompetition.MatrixPolynomial.Main

@[expose] public section

open scoped Topology Matrix.Norms.L2Operator
open Filter

namespace StructureCompetition.MatrixPolynomial


open Polynomial
/-! Fixed-degree coefficient space, MATRIX-POLYNOMIAL §3.
All D+1 real coefficients may vary, including the leading coefficient. -/

abbrev CoeffVector (D : ℕ) := Fin (D+1) → ℝ

variable {D : ℕ}

noncomputable def coeffVector (D : ℕ) (p : ℝ[X]) : CoeffVector D := fun i => p.coeff i.val

noncomputable def fromVector (a : CoeffVector D) : ℝ[X] :=
  ∑ i : Fin (D+1), C (a i) * X ^ i.val

lemma fromVector_coeff (a : CoeffVector D) (i : Fin (D+1)) :
    (fromVector a).coeff i.val = a i := by
  rw [fromVector, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, ← Fin.ext_iff]
  simp

lemma fromVector_left {p : ℝ[X]} (hd : p.natDegree ≤ D) :
    fromVector (coeffVector D p) = p :=
  (Fin.sum_univ_eq_sum_range (fun i => C (p.coeff i) * X ^ i) (D+1)).trans
    (p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd)).symm

lemma fromVector_degree (a : CoeffVector D) (ha : a (Fin.last D) ≠ 0) :
    (fromVector a).natDegree = D := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ i.2)
  · exact (fromVector_coeff a (Fin.last D)).trans_ne ha

lemma continuous_coeff_eval :
    Continuous (fun t : CoeffVector D × ℝ => (fromVector t.1).eval t.2) := by
  simp only [fromVector,eval_finsetSum,eval_mul,eval_pow,eval_X,eval_C]
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).mul (continuous_snd.pow _)

lemma continuous_coeff_eval_at (x : ℝ) :
    Continuous (fun a : CoeffVector D => (fromVector a).eval x) :=
  continuous_coeff_eval.comp (continuous_id.prodMk continuous_const)

lemma nearby_vector_odd (P : OddPosLeadPoly) (hd : P.p.natDegree = D) :
    ∀ᶠ a in 𝓝 (coeffVector D P.p),
      ∃ Q : OddPosLeadPoly, Q.p = fromVector a ∧ Q.p.natDegree = D := by
  have hlead : 0 < coeffVector D P.p (Fin.last D) := by
    change 0 < P.p.coeff D
    rw [← hd, coeff_natDegree]; exact P.pos_lead
  filter_upwards [(continuous_apply (Fin.last D)).continuousAt.preimage_mem_nhds
    (x := coeffVector D P.p) (Ioi_mem_nhds hlead)] with a ha
  have ha' : 0 < a (Fin.last D) := ha
  have h := fromVector_degree a ha'.ne'
  have hpos : 0 < (fromVector a).leadingCoeff := by
    rw [← coeff_natDegree, h]; exact ha'.trans_eq (fromVector_coeff a (Fin.last D)).symm
  exact ⟨⟨fromVector a, h.symm ▸ (hd ▸ P.odd_deg), hpos⟩, rfl, h⟩

/-- Local extrema of the original nonconstant polynomial have strict
separation from both endpoints of a sufficiently small closed bracket. -/
lemma strict_bracket (P : OddPosLeadPoly) {x : ℝ} (hx : IsLocalExtr P.p.eval x)
    {U : Set ℝ} (hu : U ∈ 𝓝 x) :
    ∃ a b : ℝ, a < x ∧ x < b ∧ Set.Icc a b ⊆ U ∧
    ((P.p.eval x < P.p.eval a ∧ P.p.eval x < P.p.eval b) ∨
     (P.p.eval a < P.p.eval x ∧ P.p.eval b < P.p.eval x)) := by
  have hne : P.p - C (P.p.eval x) ≠ 0 := by
    intro h
    have he := P.degree_pos
    rw [sub_eq_zero.mp h,natDegree_C] at he
    exact lt_irrefl _ he
  have hf : ∀ᶠ y in 𝓝[≠] x, P.p.eval x ≠ P.p.eval y := by
    filter_upwards [(finite_setOfPred_isRoot hne).eventually_cofinite_notMem.filter_mono
      (nhdsNE_le_cofinite x)] with y hy
    intro h
    apply hy
    change (P.p - C (P.p.eval x)).eval y = 0
    rw [eval_sub,eval_C,h,sub_self]
  obtain ⟨V,hv,hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hf
  have aux {W : Set ℝ} (hw : W ∈ 𝓝 x) :
      ∃ a b : ℝ, a < x ∧ x < b ∧ Set.Icc a b ⊆ U ∧ a ∈ W ∧ b ∈ W ∧
        P.p.eval x ≠ P.p.eval a ∧ P.p.eval x ≠ P.p.eval b := by
    obtain ⟨l,r,⟨hl,hr⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (inter_mem hu (inter_mem hw hv))
    obtain ⟨a,hla,hax⟩ := exists_between hl
    obtain ⟨b,hxb,hbr⟩ := exists_between hr
    have ha := hsub ⟨hla,hax.trans hr⟩
    have hb := hsub ⟨hl.trans hxb,hbr⟩
    exact ⟨a,b,hax,hxb,(Set.Icc_subset_Ioo hla hbr).trans (fun _ h => (hsub h).1),
      ha.2.1,hb.2.1,hs ⟨ha.2.2,hax.ne⟩,hs ⟨hb.2.2,hxb.ne'⟩⟩
  rcases hx with h|h
  · obtain ⟨a,b,h1,h2,h3,h4,h5,h6,h7⟩ := aux h
    exact ⟨a,b,h1,h2,h3,Or.inl ⟨lt_of_le_of_ne h4 h6,lt_of_le_of_ne h5 h7⟩⟩
  · obtain ⟨a,b,h1,h2,h3,h4,h5,h6,h7⟩ := aux h
    exact ⟨a,b,h1,h2,h3,Or.inr ⟨lt_of_le_of_ne h4 h6.symm,lt_of_le_of_ne h5 h7.symm⟩⟩

lemma extr_inside_bracket (p : ℝ[X]) {a x b : ℝ} (ha : a < x) (hb : x < b)
    (h : (p.eval x < p.eval a ∧ p.eval x < p.eval b) ∨
         (p.eval a < p.eval x ∧ p.eval b < p.eval x)) :
    ∃ y ∈ Set.Icc a b, IsLocalExtr p.eval y := by
  have hx : x ∈ Set.Icc a b := ⟨ha.le,hb.le⟩
  rcases h with h|h
  · obtain ⟨y,hy,hm⟩ := isCompact_Icc.exists_isMinOn ⟨x,hx⟩ p.continuous.continuousOn
    have hxy : p.eval y ≤ p.eval x := hm hx
    have h1 : a ≠ y := fun e => (hxy.trans_lt h.1).ne (congrArg p.eval e.symm)
    have h2 : y ≠ b := fun e => (hxy.trans_lt h.2).ne (congrArg p.eval e)
    exact ⟨y,hy,Or.inl (hm.isLocalMin (Icc_mem_nhds (lt_of_le_of_ne hy.1 h1)
      (lt_of_le_of_ne hy.2 h2)))⟩
  · obtain ⟨y,hy,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨x,hx⟩ p.continuous.continuousOn
    have hxy : p.eval x ≤ p.eval y := hm hx
    have h1 : a ≠ y := fun e => (h.1.trans_le hxy).ne (congrArg p.eval e)
    have h2 : y ≠ b := fun e => (h.2.trans_le hxy).ne (congrArg p.eval e.symm)
    exact ⟨y,hy,Or.inr (hm.isLocalMax (Icc_mem_nhds (lt_of_le_of_ne hy.1 h1)
      (lt_of_le_of_ne hy.2 h2)))⟩

theorem nearby_extremum (P : OddPosLeadPoly) (hd : P.p.natDegree = D)
    {x : ℝ} (hx : IsLocalExtr P.p.eval x) {U : Set ℝ} (hu : U ∈ 𝓝 x) :
    ∀ᶠ a in 𝓝 (coeffVector D P.p), ∃ y ∈ U, IsLocalExtr (fromVector a).eval y := by
  obtain ⟨l,r,hl,hr,hs,he⟩ := strict_bracket P hx hu
  have ht (z : ℝ) : Tendsto (fun a : CoeffVector D => (fromVector a).eval z)
      (𝓝 (coeffVector D P.p)) (𝓝 (P.p.eval z)) := by
    simpa only [fromVector_left hd.le] using (continuous_coeff_eval_at z).tendsto (coeffVector D P.p)
  have hstable : ∀ᶠ a in 𝓝 (coeffVector D P.p),
      ((fromVector a).eval x < (fromVector a).eval l ∧ (fromVector a).eval x < (fromVector a).eval r) ∨
      ((fromVector a).eval l < (fromVector a).eval x ∧ (fromVector a).eval r < (fromVector a).eval x) := by
    rcases he with h|h
    · exact (((ht x).eventually_lt (ht l) h.1).and
        ((ht x).eventually_lt (ht r) h.2)).mono fun _ h => Or.inl h
    · exact (((ht l).eventually_lt (ht x) h.1).and
        ((ht r).eventually_lt (ht x) h.2)).mono fun _ h => Or.inr h
  filter_upwards [hstable] with a ha
  obtain ⟨y,hy,he⟩ := extr_inside_bracket (fromVector a) hl hr ha
  exact ⟨y,hs hy,he⟩

end StructureCompetition.MatrixPolynomial
