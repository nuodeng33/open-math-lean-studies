module

public import StructureCompetition.Symmetric.FramePaths

/-!
# Raw quadratic parameters at and below the square budget

The dependence test uses constancy of the signs of the real weights. It
works even if some of the vectors vanish. In the thin case we can adjoin
one independent direction. It witnesses an obstruction to lifting targets
at a vanishing coefficient.
-/

@[expose] public section
open scoped Matrix Matrix.Norms.Elementwise Topology
open Filter
namespace StructureCompetition.RankOneAtom
open HermMat Matrix
variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}

theorem closure_raw_range :
    closure (Set.range (rawMap (𝕜 := 𝕜) (n := n) (m := m))) = rankLocus 𝕜 n m := by
  rw [raw_range, (isClosed_rankLocus m).closure_eq]

lemma raw_trace_pos_iff (a : ℝ) {v : Fin n → 𝕜} (hv : v ≠ 0) :
    0 < atomTrace (mkAtom a v) ↔ 0 < a := by
  rw [atomTrace, mkAtom_coe, coe_smul, trace_smul, smul_eq_mul,
    ← RCLike.real_smul_eq_coe_mul, RCLike.smul_re, re_trace_rankOne]
  have hs : 0 < ∑ i, ‖v i‖ ^ 2 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ i,sq_pos_of_ne_zero
      (norm_ne_zero_iff.mpr hi)⟩
  exact mul_pos_iff_of_pos_right hs

/-- A full-rank lift has inertia determined entirely by its weight signs. -/
lemma raw_posIndex_full_rank {P : Raw 𝕜 n m} (hr : (rawMap P).1.rank = m) :
    posIndex (rawMap P) = (Finset.univ.filter fun i => 0 < (P i).1).card := by
  have h := ((raw_full_rank_iff P).mp hr).1
  refine (saturated_inertia (collapse P) hr).1.trans ?_
  exact congrArg Finset.card (Finset.filter_congr fun i _ =>
    raw_trace_pos_iff _ (h.ne_zero i))

/-- At a point of openness with nonzero coefficients, every nearby
full-rank target must have the same inertia. The two extreme allowable
inertias force rank m, even if a column of the original tuple vanishes. -/
theorem raw_open_full_rank_of_weights_ne (hm : m ≤ n) {P : Raw 𝕜 n m}
    (ho : P ∈ openLocus rawMap) (hw : ∀ i, (P i).1 ≠ 0) :
    (rawMap P).1.rank = m := by
  let Y := rawMap P
  have hr : posIndex Y + negIndex Y ≤ m := by
    rw [posIndex_add_negIndex_eq_rank]
    exact effMap_rank_le (collapse P)
  have hu : ∀ᶠ Q in 𝓝 P, ∀ i, 0 < (Q i).1 ↔ 0 < (P i).1 := by
    refine eventually_all.mpr fun i => ?_
    have hc : Continuous (fun Q : Raw 𝕜 n m => (Q i).1) :=
      continuous_fst.comp (continuous_apply i)
    rcases lt_or_gt_of_ne (hw i) with h | h
    · exact (hc.continuousAt.eventually (gt_mem_nhds h)).mono fun _ h' =>
        iff_of_false (not_lt.mpr (le_of_lt h')) (not_lt.mpr h.le)
    · exact (hc.continuousAt.eventually (lt_mem_nhds h)).mono fun _ h' =>
        iff_of_true h' h
  have hv := ho _ hu
  rw [closure_raw_range, mem_nhdsWithin] at hv
  obtain ⟨V,hV,hY,hsub⟩ := hv
  have hp (p : ℕ) (hp : p ≤ m) (hs : Y ∈ sigLocus 𝕜 n m p) :
      p = (Finset.univ.filter fun i => 0 < (P i).1).card := by
    rw [← closure_stratum hp hm] at hs
    obtain ⟨Z,hz,hst⟩ := mem_closure_iff.mp hs V hV hY
    have hz' := rank_of_stratum hp hst
    obtain ⟨Q,hQ,rfl⟩ := hsub ⟨hz,hz'.le⟩
    exact hst.1.symm.trans ((raw_posIndex_full_rank hz').trans
      (congrArg Finset.card (Finset.filter_congr fun i _ => hQ i)))
  have he := (hp (posIndex Y) (by omega) ⟨le_rfl,by omega⟩).trans
    (hp (m - negIndex Y) (by omega) ⟨by omega,by omega⟩).symm
  change Y.1.rank = m
  rw [← posIndex_add_negIndex_eq_rank]
  omega

/-- Move exactly the zero weights into the positive half-line. -/
noncomputable def fillWeights (P : Raw 𝕜 n m) (t : ℝ) : Raw 𝕜 n m :=
  fun i => (if (P i).1 = 0 then t else (P i).1, (P i).2)

lemma continuous_fillWeights (P : Raw 𝕜 n m) : Continuous (fillWeights P) := by
  apply continuous_pi
  intro i
  by_cases hi : (P i).1 = 0
  · simp only [fillWeights, hi, ↓reduceIte]
    exact continuous_id.prodMk continuous_const
  · simp only [fillWeights, hi, ↓reduceIte]
    exact continuous_const

lemma fillWeights_zero (P : Raw 𝕜 n m) : fillWeights P 0 = P := by
  funext i
  apply Prod.ext
  · by_cases hi : (P i).1 = 0 <;> simp [fillWeights,hi]
  · rfl

lemma fillWeights_ne (P : Raw 𝕜 n m) {t : ℝ} (ht : t ≠ 0) (i : Fin m) :
    (fillWeights P t i).1 ≠ 0 := by
  simp only [fillWeights]
  split <;> assumption

/-- Necessary for robustness, including at the square budget. Varying
only zero weights leaves the entire frame and its dependencies fixed. -/
theorem raw_robust_independent (hm : m ≤ n) {P : Raw 𝕜 n m}
    (hP : P ∈ robustLocus rawMap) : LinearIndependent 𝕜 (fun i => (P i).2) := by
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), fillWeights P t ∈ openLocus rawMap :=
    (continuous_fillWeights P).continuousWithinAt (s := Set.Ioi 0)
      (by rw [fillWeights_zero]; exact mem_interior_iff_mem_nhds.mp hP)
  obtain ⟨t,ho,ht0⟩ := (ht.and (show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from
    self_mem_nhdsWithin)).exists
  exact ((raw_full_rank_iff _).mp (raw_open_full_rank_of_weights_ne hm ho
    (fillWeights_ne _ ht0.ne'))).1

/-- Local section at an active slot, normalized to return the precise
original weight and column (including its phase). -/
theorem raw_slot_section (a : ℝ) (v : Fin n → 𝕜) (ha : a ≠ 0) (hv : v ≠ 0) :
    ∃ g : RankOneAtom 𝕜 n → ℝ × (Fin n → 𝕜),
      ContinuousAt g (mkAtom a v) ∧ g (mkAtom a v) = (a,v) ∧
      ∀ᶠ A in 𝓝 (mkAtom a v), mkAtom (g A).1 (g A).2 = A := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  let u : Fin n → 𝕜 := Pi.single i 1
  let b : 𝕜 := (a : 𝕜) * star (v i)
  let A := mkAtom a v
  have hb : b ≠ 0 := mul_ne_zero (by exact_mod_cast ha) (star_ne_zero.mpr hi)
  have he : A.1.1 *ᵥ u = b • v := by
    simp only [A, mkAtom_coe, coe_smul, smul_mulVec, rankOne_mulVec,
      u, dotProduct_single_one, Pi.star_apply, smul_smul, b]
  have hn : A.1.1 *ᵥ u ≠ 0 := by rw [he]; exact smul_ne_zero hb hv
  have hp := (pivot_recovers_atom A u hn).1
  let g : RankOneAtom 𝕜 n → ℝ × (Fin n → 𝕜) :=
    fun X => ((pivotValue u X.1)⁻¹ * ‖b‖ ^ 2, b⁻¹ • (X.1.1 *ᵥ u))
  have hsec (X : RankOneAtom 𝕜 n) (hx : X.1.1 *ᵥ u ≠ 0) :
      mkAtom (g X).1 (g X).2 = X := by
    refine Eq.trans ?_ (pivot_recovers_atom X u hx).2
    apply Subtype.ext
    simp only [g, pivot, mkAtom_coe, rankOne_smul, smul_smul, norm_inv,
      inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)), mul_one]
  have hc : Continuous (fun X : RankOneAtom 𝕜 n => X.1.1 *ᵥ u) :=
    (continuous_subtypeVal.comp continuous_subtypeVal).matrix_mulVec continuous_const
  refine ⟨g, ?_, ?_, (hc.continuousAt.eventually_ne hn).mono hsec⟩
  · exact ((((continuous_pivotValue u).comp continuous_subtypeVal).continuousAt.inv₀ hp).mul
      continuousAt_const).prodMk_nhds ((continuous_const (y := b⁻¹)).smul hc).continuousAt
  · have hgv : (g A).2 = v := by
      dsimp only [g]
      rw [he, inv_smul_smul₀ hb]
    refine Prod.ext ?_ hgv
    have h := congrArg Subtype.val (hsec A hn)
    rw [mkAtom_coe, hgv] at h
    exact smul_left_injective ℝ (mt (rankOne_eq_zero_iff v).mp hv) h

/-- The product of the slot sections is a local right inverse through P. -/
theorem collapse_section {P : Raw 𝕜 n m} (ha : ∀ i, (P i).1 ≠ 0) (hv : ∀ i, (P i).2 ≠ 0) :
    ∃ g : (Fin m → RankOneAtom 𝕜 n) → Raw 𝕜 n m,
      ContinuousAt g (collapse P) ∧ g (collapse P) = P ∧
      ∀ᶠ A in 𝓝 (collapse P), collapse (g A) = A := by
  choose f hf he hs using fun i => raw_slot_section _ _ (ha i) (hv i)
  refine ⟨fun A i => f i (A i), ?_,funext he, ?_⟩
  · exact tendsto_pi_nhds.mpr fun i => (hf i).tendsto.comp (continuous_apply i).continuousAt
  · have h : ∀ᶠ A in 𝓝 (collapse P), ∀ i, mkAtom (f i (A i)).1 (f i (A i)).2 = A i := by
      refine eventually_all.mpr fun i => ?_
      exact ((continuous_apply i).continuousAt (x := collapse P)).eventually (hs i)
    exact h.mono fun _ h => funext h

theorem raw_full_rank_open {P : Raw 𝕜 n m} (hr : (rawMap P).1.rank = m) :
    P ∈ openLocus rawMap := by
  obtain ⟨hv,ha⟩ := (raw_full_rank_iff P).mp hr
  obtain ⟨f,hf,he,hs⟩ := collapse_section ha hv.ne_zero
  intro U hU
  have hV : ∀ᶠ A in 𝓝 (collapse P), f A ∈ U := hf.preimage_mem_nhds (by rwa [he])
  have h := full_rank_open (A := collapse P) hr _ (hV.and hs)
  rw [closure_raw_range, ← closure_range_effMap]
  refine mem_of_superset h ?_
  rintro _ ⟨A,⟨hA,hc⟩,rfl⟩
  exact ⟨f A,hA,congrArg (effMap 𝕜 n m) hc⟩

theorem raw_full_rank_robust {P : Raw 𝕜 n m} (hr : (rawMap P).1.rank = m) :
    P ∈ robustLocus rawMap := by
  obtain ⟨hv,ha⟩ := (raw_full_rank_iff P).mp hr
  have hc : Continuous (fun Q : Raw 𝕜 n m => fun i => (Q i).2) :=
    continuous_pi fun i => continuous_snd.comp (continuous_apply i)
  have hi : ∀ᶠ Q in 𝓝 P, LinearIndependent 𝕜 (fun i => (Q i).2) :=
    hc.continuousAt (isOpen_setOfPred_linearIndependent.mem_nhds hv)
  have hw : ∀ᶠ Q in 𝓝 P, ∀ i, (Q i).1 ≠ 0 := eventually_all.mpr fun i =>
    (continuous_fst.comp (continuous_apply i)).continuousAt.eventually_ne (ha i)
  exact mem_interior_iff_mem_nhds.mpr ((hi.and hw).mono fun Q h =>
    raw_full_rank_open ((raw_full_rank_iff Q).mpr h))

/-- The image of the raw output lies in the span of the stored columns,
including any columns that are inactive. -/
theorem raw_range_le_span (P : Raw 𝕜 n m) :
    (rawMap P).1.mulVecLin.range ≤ Submodule.span 𝕜 (Set.range fun i => (P i).2) := by
  change _ ≤ Submodule.span 𝕜 (Set.range (frame P).col)
  rw [← range_mulVecLin, raw_factor, Matrix.mul_assoc, mulVecLin_mul]
  exact LinearMap.range_comp_le_range _ _

theorem raw_range_eq_span {P : Raw 𝕜 n m} (hr : (rawMap P).1.rank = m) :
    (rawMap P).1.mulVecLin.range = Submodule.span 𝕜 (Set.range fun i => (P i).2) := by
  apply Submodule.eq_of_le_of_finrank_eq (raw_range_le_span P)
  rw [finrank_range_mulVecLin, hr]
  change m = Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range (frame P).col))
  rw [finrank_span_range_col, (frame_rank_iff P).mpr ((raw_full_rank_iff P).mp hr).1]

lemma raw_extra_direction (hm : m < n) {P : Raw 𝕜 n m}
    (hv : LinearIndependent 𝕜 (fun i => (P i).2)) :
    ∃ w, w ∉ Submodule.span 𝕜 (Set.range fun i => (P i).2) := by
  obtain ⟨w,hw⟩ := exists_linearIndependent_cons_of_lt_finrank hv (by
    rw [Module.finrank_pi, Fintype.card_fin]; exact hm)
  exact ⟨w,(linearIndependent_finCons.mp hw).2⟩

/-- Thin-frame obstruction to pointwise openness at a zero coefficient.
A fixed external direction w stays outside the span in an entire
neighborhood. Replacing the inactive column by w, then filling all zero
weights, produces arbitrarily close targets whose range contains w. -/
theorem raw_thin_inactive_not_open (hm : m < n) {P : Raw 𝕜 n m}
    (hv : LinearIndependent 𝕜 (fun i => (P i).2)) (i : Fin m) (hi : (P i).1 = 0) :
    P ∉ openLocus rawMap := by
  obtain ⟨w,hw⟩ := raw_extra_direction hm hv
  let F : Raw 𝕜 n m → Fin (m+1) → Fin n → 𝕜 := fun Q => Fin.cons w (fun j => (Q j).2)
  have hc : Continuous F := continuous_const.finCons
    (continuous_pi fun j => continuous_snd.comp (continuous_apply j))
  have hu : ∀ᶠ Q in 𝓝 P, LinearIndependent 𝕜 (F Q) :=
    hc.continuousAt (isOpen_setOfPred_linearIndependent.mem_nhds (hv.finCons hw))
  let V := Function.update (fun j => (P j).2) i w
  let B : Raw 𝕜 n m := fun j => ((P j).1, V j)
  have hb : LinearIndependent 𝕜 V :=
    replace_independent hv i (fun h => hw (Submodule.span_mono (Set.image_subset_range _ _) h))
  have he : collapse B = collapse P := by
    funext j
    by_cases hj : j = i
    · subst j; apply Subtype.ext; simp [collapse,B,hi]
    · simp [collapse,B,V,Function.update_of_ne hj]
  have ht : Tendsto (fun t => rawMap (fillWeights B t)) (𝓝[>] (0 : ℝ))
      (𝓝[closure (Set.range (rawMap (m := m)))] (rawMap P)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun _ =>
      subset_closure (Set.mem_range_self _)⟩
    have h0 : rawMap (fillWeights B 0) = rawMap P := by
      rw [fillWeights_zero,rawMap,he]; rfl
    rw [← h0]
    exact (continuous_rawMap.comp (continuous_fillWeights B)).continuousWithinAt
  intro ho
  obtain ⟨t,ht0,Q,hQ,hout⟩ := ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and
    (ht.eventually (ho _ hu))).exists
  have hr := (raw_full_rank_iff (fillWeights B t)).mpr ⟨hb, fillWeights_ne _ ht0.ne'⟩
  apply (linearIndependent_finCons.mp hQ).2
  apply raw_range_le_span Q
  rw [hout, raw_range_eq_span hr]
  exact Submodule.subset_span (show w ∈ Set.range V from ⟨i,Function.update_self ..⟩)

/-- In strict codimension, raw robustness is equivalent to independence
and nonvanishing of every weight, with the actual product topology. -/
theorem raw_thin_robust_iff (hm : m < n) (P : Raw 𝕜 n m) :
    P ∈ robustLocus rawMap ↔
      LinearIndependent 𝕜 (fun i => (P i).2) ∧ ∀ i, (P i).1 ≠ 0 := by
  refine ⟨fun h => ?_,fun h => raw_full_rank_robust ((raw_full_rank_iff P).mpr h)⟩
  have hv := raw_robust_independent hm.le h
  exact ⟨hv,fun i hi => raw_thin_inactive_not_open hm hv i hi (robustLocus_subset_openLocus _ h)⟩

theorem raw_thin_robust_iff_full_rank (hm : m < n) (P : Raw 𝕜 n m) :
    P ∈ robustLocus rawMap ↔ (rawMap P).1.rank = m := by
  rw [raw_thin_robust_iff hm,raw_full_rank_iff]

theorem raw_thin_robust_iff_collapse (h2 : 2 ≤ m) (hm : m < n) (P : Raw 𝕜 n m) :
    P ∈ robustLocus rawMap ↔ collapse P ∈ robustLocus (effMap 𝕜 n m) := by
  rw [raw_thin_robust_iff_full_rank hm,robust_iff_full_rank h2 hm.le]
  rfl

/-- The closed outputs indexed by the actual robust components in raw
coordinates. In particular no sign or orientation labels are imposed. -/
noncomputable def rawOutputs (𝕜 : Type*) [RCLike 𝕜] (n m : ℕ)
    (c : ConnectedComponents (robustLocus (rawMap (𝕜 := 𝕜) (n := n) (m := m)))) :
    Set (HermMat 𝕜 n) :=
  closure (rawMap '' componentSet rawMap c)

end StructureCompetition.RankOneAtom
