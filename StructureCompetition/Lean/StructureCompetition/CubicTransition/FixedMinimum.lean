module

public import StructureCompetition.CubicTransition.ProfilesFixed

/-!
# The minimum in (5) at arbitrary trial heights

An interior spectral position forces positive split lengths for each
positive height and bounded objective. At zero height every split has
the same objective. These facts also handle joint continuity.
-/

@[expose] public section

namespace StructureCompetition.CubicTransition

open Set Filter Topology

variable {t ζ x h s B : ℝ}

/-- The minimum over the open splitting interval at an interior weight. -/
noncomputable def fixedMinimum (t ζ x h : ℝ) :=
  sInf (fixedObjective t ζ x h '' Ioo (0:ℝ) 1)

private lemma trial_nonempty (t ζ x h : ℝ) :
    (fixedObjective t ζ x h '' Ioo (0:ℝ) 1).Nonempty :=
  ⟨_, 1/2, ⟨by norm_num,by norm_num⟩, rfl⟩

lemma fixed_trial_bounds (ht : 1 ≤ t) (hζ : 0 ≤ ζ) (hx : x ∈ Icc (0:ℝ) 1)
    (hh : 0 ≤ h) (hs : s ∈ Ioo (0:ℝ) 1) (hf : fixedObjective t ζ x h s ≤ B) :
    h ≤ B ∧ x*h ≤ s*B ∧ (1-x)*h ≤ (1-s)*B := by
  have hy := sub_nonneg.mpr hx.2
  have hs' := sub_pos.mpr hs.2
  have ha := (add_le_add (mul_le_mul_of_nonneg_left (fixedTerm_ge ht hζ hh hs.1) hx.1)
    (mul_le_mul_of_nonneg_left (fixedTerm_ge ht hζ hh hs') hy)).trans hf
  have hb := mul_nonneg hx.1 (div_nonneg hh hs.1.le)
  have hc := mul_nonneg hy (div_nonneg hh hs'.le)
  have h₁ : x*h ≤ s*B := by
    rw [← div_le_iff₀' hs.1, mul_div_assoc]
    linarith
  have h₂ : (1-x)*h ≤ (1-s)*B := by
    rw [← div_le_iff₀' hs', mul_div_assoc]
    linarith
  exact ⟨by linarith, h₁, h₂⟩

lemma fixedMinimum_base (ht : 1 ≤ t) (ζ x : ℝ) :
    fixedMinimum t ζ x 0 = ζ^t := by
  have hp : 0 < t := by linarith
  have he (u : ℝ) : fixedObjective t ζ x 0 u = ζ^t := by
    simp only [fixedObjective,fixedTerm,zero_div,Real.zero_rpow (one_div_pos.mpr hp).ne',add_zero]
    ring
  apply IsLeast.csInf_eq
  refine ⟨⟨1/2,⟨by norm_num,by norm_num⟩,he _⟩, ?_⟩
  rintro _ ⟨u,_,rfl⟩
  exact (he _).ge

lemma fixedMinimum_ge (ht : 1 ≤ t) (hζ : 0 ≤ ζ) (hx : x ∈ Icc (0:ℝ) 1)
    (hh : 0 ≤ h) : h ≤ fixedMinimum t ζ x h := by
  apply le_csInf (trial_nonempty _ _ _ _)
  rintro _ ⟨s,hs,rfl⟩
  exact (fixed_trial_bounds ht hζ hx hh hs le_rfl).1

lemma fixedMinimum_le (ht : 1 ≤ t) (hζ : 0 ≤ ζ) (hx : x ∈ Icc (0:ℝ) 1)
    (hh : 0 ≤ h) (hs : s ∈ Ioo (0:ℝ) 1) :
    fixedMinimum t ζ x h ≤ fixedObjective t ζ x h s := by
  unfold fixedMinimum
  refine csInf_le ?_ ⟨s,hs,rfl⟩
  refine ⟨h,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  exact (fixed_trial_bounds ht hζ hx hh hu le_rfl).1

/-- A bounded minimizing sequence has an interior cluster point if the
limiting weight and limiting height are interior and positive. -/
theorem fixed_trial_limit (ht : 1 ≤ t) (hx : x ∈ Ioo (0:ℝ) 1) (hh : 0 < h)
    {Z X H K : ℕ → ℝ} (hz : Tendsto Z atTop (𝓝 ζ)) (hx' : Tendsto X atTop (𝓝 x))
    (hh' : Tendsto H atTop (𝓝 h)) (hk : Tendsto K atTop (𝓝 B))
    (hZ : ∀ i, 0 ≤ Z i) (hX : ∀ i, X i ∈ Icc (0:ℝ) 1) (hH : ∀ i, 0 ≤ H i)
    (he : ∀ i, ∃ s ∈ Ioo (0:ℝ) 1, fixedObjective t (Z i) (X i) (H i) s ≤ K i) :
    ∃ s ∈ Ioo (0:ℝ) 1, fixedObjective t ζ x h s ≤ B := by
  choose S hs hF using he
  have hb i := (fixed_trial_bounds ht (hZ i) (hX i) (hH i) (hs i) (hF i)).2
  obtain ⟨s, hmem, φ, hφ, hs'⟩ := isCompact_Icc.tendsto_subseq
    (x := S) (fun i => Ioo_subset_Icc_self (hs i))
  have hm := hφ.tendsto_atTop
  have h₁ : x*h ≤ s*B := le_of_tendsto_of_tendsto' ((hx'.mul hh').comp hm)
    (hs'.mul (hk.comp hm)) (fun i => (hb (φ i)).1)
  have h₂ : (1-x)*h ≤ (1-s)*B := le_of_tendsto_of_tendsto' (((hx'.const_sub 1).mul hh').comp hm)
    ((hs'.const_sub 1).mul (hk.comp hm)) (fun i => (hb (φ i)).2)
  have hpos : s ∈ Ioo (0:ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hmem.1 ?_, lt_of_le_of_ne hmem.2 ?_⟩
    · intro he
      rw [← he,zero_mul] at h₁
      exact (mul_pos hx.1 hh).not_ge h₁
    · intro he
      rw [he,sub_self,zero_mul] at h₂
      exact (mul_pos (sub_pos.mpr hx.2) hh).not_ge h₂
  have hf := tendsto_fixedObjective ht hpos (hz.comp hm) (hx'.comp hm) (hh'.comp hm) hs'
  exact ⟨s,hpos,le_of_tendsto_of_tendsto' hf (hk.comp hm) (fun i => hF (φ i))⟩

theorem fixedMinimum_isLeast (ht : 1 ≤ t) (hζ : 0 ≤ ζ) (hx : x ∈ Ioo (0:ℝ) 1)
    (hh : 0 ≤ h) :
    IsLeast (fixedObjective t ζ x h '' Ioo (0:ℝ) 1) (fixedMinimum t ζ x h) := by
  have hx' := Ioo_subset_Icc_self hx
  refine ⟨?_, ?_⟩
  · rcases hh.eq_or_lt with rfl|hp
    · refine ⟨1/2, ⟨by norm_num,by norm_num⟩, ?_⟩
      rw [fixedMinimum_base ht]
      have ht' : 0 < t := by linarith
      simp only [fixedObjective,fixedTerm,zero_div,Real.zero_rpow (one_div_pos.mpr ht').ne',add_zero]
      ring
    let m := fixedMinimum t ζ x h
    obtain ⟨K,hK,hp'⟩ := exists_seq_forall_of_frequently
      (show ∃ᶠ a in 𝓝[>] m, m < a from (show ∀ᶠ a in 𝓝[>] m, m < a from
        self_mem_nhdsWithin).frequently)
    have he i : ∃ s ∈ Ioo (0:ℝ) 1, fixedObjective t ζ x h s ≤ K i := by
      obtain ⟨_,⟨s,hs,rfl⟩,hle⟩ := exists_lt_of_csInf_lt (trial_nonempty t ζ x h) (hp' i)
      exact ⟨s,hs,hle.le⟩
    obtain ⟨s,hs,hF⟩ := fixed_trial_limit ht hx hp tendsto_const_nhds tendsto_const_nhds
      tendsto_const_nhds (hK.mono_right nhdsWithin_le_nhds) (fun _ => hζ)
      (fun _ => hx') (fun _ => hp.le) he
    exact ⟨s,hs,le_antisymm hF (fixedMinimum_le ht hζ hx' hp.le hs)⟩
  · rintro _ ⟨s,hs,rfl⟩
    exact fixedMinimum_le ht hζ hx' hh hs

theorem fixedMinimum_strict (ht : 1 ≤ t) (hζ : 0 ≤ ζ) (hx : x ∈ Ioo (0:ℝ) 1) :
    StrictMonoOn (fixedMinimum t ζ x) (Ici 0) := by
  intro a ha b hb hab
  obtain ⟨s,hs,he⟩ := (fixedMinimum_isLeast ht hζ hx hb).1
  have hx' := Ioo_subset_Icc_self hx
  exact (fixedMinimum_le ht hζ hx' ha hs).trans_lt
    ((fixedObjective_strict ht hζ hx' hs ha hb hab).trans_eq he)

theorem fixedMinimum_atTop (ht : 1 ≤ t) (hζ : 0 ≤ ζ) (hx : x ∈ Icc (0:ℝ) 1) :
    Tendsto (fixedMinimum t ζ x) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ tendsto_id
  filter_upwards [eventually_ge_atTop (0:ℝ)] with h hh
  exact fixedMinimum_ge ht hζ hx hh

section Continuity

variable {ι : Type*} {l : Filter ι} {Z X H S : ι → ℝ}

theorem tendsto_fixedMinimum [l.IsCountablyGenerated] (ht : 1 ≤ t)
    (hζ : 0 ≤ ζ) (hx : x ∈ Ioo (0:ℝ) 1) (hh : 0 ≤ h)
    (hz : Tendsto Z l (𝓝 ζ)) (hx' : Tendsto X l (𝓝 x)) (hh' : Tendsto H l (𝓝 h))
    (hZ : ∀ᶠ i in l, 0 ≤ Z i) (hX : ∀ᶠ i in l, X i ∈ Ioo (0:ℝ) 1)
    (hH : ∀ᶠ i in l, 0 ≤ H i) :
    Tendsto (fun i => fixedMinimum t (Z i) (X i) (H i)) l (𝓝 (fixedMinimum t ζ x h)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    rcases hh.eq_or_lt with rfl|hp
    · rw [fixedMinimum_base ht] at ha
      have hl := hz.rpow_const (p := t) (Or.inr (by linarith))
      filter_upwards [hZ,hX,hH,hl.eventually_const_lt ha] with i hi hi' hi'' hle
      have hm := (fixedMinimum_strict ht hi hi').monotoneOn
        (show (0:ℝ) ∈ Ici (0:ℝ) from le_rfl) hi'' hi''
      rw [fixedMinimum_base ht] at hm
      exact hle.trans_le hm
    by_contra hn
    have hf : ∃ᶠ i in l, fixedMinimum t (Z i) (X i) (H i) ≤ a :=
      (not_eventually.mp hn).mono fun _ hi => le_of_not_gt hi
    obtain ⟨φ,hφ,hp'⟩ := exists_seq_forall_of_frequently
      (hf.and_eventually (hZ.and (hX.and hH)))
    have he i : ∃ s ∈ Ioo (0:ℝ) 1, fixedObjective t (Z (φ i)) (X (φ i)) (H (φ i)) s ≤ a := by
      obtain ⟨hl,hi,hi',hi''⟩ := hp' i
      obtain ⟨s,hs,hF⟩ := (fixedMinimum_isLeast ht hi hi' hi'').1
      exact ⟨s,hs,hF.trans_le hl⟩
    obtain ⟨s,hs,hF⟩ := fixed_trial_limit ht hx hp (hz.comp hφ) (hx'.comp hφ) (hh'.comp hφ)
      tendsto_const_nhds (fun i => (hp' i).2.1)
      (fun i => Ioo_subset_Icc_self (hp' i).2.2.1) (fun i => (hp' i).2.2.2) he
    exact ha.not_ge ((fixedMinimum_le ht hζ (Ioo_subset_Icc_self hx) hp.le hs).trans hF)
  · intro a ha
    obtain ⟨s,hs,he⟩ := (fixedMinimum_isLeast ht hζ hx hh).1
    have hl := tendsto_fixedObjective ht hs hz hx' hh' tendsto_const_nhds
    filter_upwards [hZ,hX,hH,hl.eventually_lt_const (he.trans_lt ha)] with i hi hi' hi'' hF
    exact (fixedMinimum_le ht hi (Ioo_subset_Icc_self hi') hi'' hs).trans_lt hF

theorem fixedMinimum_continuous (ht : 1 ≤ t) (hζ : 0 ≤ ζ) (hx : x ∈ Ioo (0:ℝ) 1) :
    ContinuousOn (fixedMinimum t ζ x) (Ici 0) := by
  intro h hh
  exact tendsto_fixedMinimum ht hζ hx hh tendsto_const_nhds tendsto_const_nhds
    (tendsto_id.mono_left nhdsWithin_le_nhds) (Eventually.of_forall fun _ => hζ)
    (Eventually.of_forall fun _ => hx) self_mem_nhdsWithin

theorem fixedMinimum_eq_one_iff (ht : 1 ≤ t) (hζ : ζ ∈ Ico (0:ℝ) 1)
    (hx : x ∈ Ioo (0:ℝ) 1) (hh : 0 ≤ h) :
    fixedMinimum t ζ x h = 1 ↔ h = fixedH t ζ x := by
  rw [← (fixedH_minimum ht hζ hx).csInf_eq]
  exact ⟨(fixedMinimum_strict ht hζ.1 hx).injOn hh
    (fixedH_pos ht hζ (Ioo_subset_Icc_self hx)).le, fun he => by rw [he]; rfl⟩

/-- Local divergence at either end of the open splitting interval.
Weights, heights and (nonnegative) folds may all vary simultaneously. -/
theorem fixedObjective_walls (ht : 1 ≤ t) (hx : x ∈ Ioo (0:ℝ) 1) (hh : 0 < h)
    (hx' : Tendsto X l (𝓝 x)) (hh' : Tendsto H l (𝓝 h))
    (hZ : ∀ᶠ i in l, 0 ≤ Z i) (hS : ∀ᶠ i in l, S i ∈ Ioo (0:ℝ) 1)
    (hs : Tendsto S l (𝓝 0) ∨ Tendsto S l (𝓝 1)) :
    Tendsto (fun i => fixedObjective t (Z i) (X i) (H i) (S i)) l atTop := by
  refine tendsto_atTop.mpr fun B => ?_
  have hX := hx'.eventually (isOpen_Ioo.mem_nhds hx)
  have hH := hh'.eventually_const_lt hh
  rcases hs with hs|hs
  · have hb := hs.mul_const B
    rw [zero_mul] at hb
    have hc := hb.eventually_lt (hx'.mul hh') (mul_pos hx.1 hh)
    filter_upwards [hZ,hS,hX,hH,hc] with i hz hi hi' hi'' hl
    have h₁ := (fixed_trial_bounds ht hz (Ioo_subset_Icc_self hi') hi''.le hi le_rfl).2.1
    exact (mul_le_mul_iff_right₀ hi.1).mp (hl.le.trans h₁)
  · have hb := (hs.const_sub 1).mul_const B
    rw [sub_self,zero_mul] at hb
    have hc := hb.eventually_lt ((hx'.const_sub 1).mul hh') (mul_pos (sub_pos.mpr hx.2) hh)
    filter_upwards [hZ,hS,hX,hH,hc] with i hz hi hi' hi'' hl
    have h₂ := (fixed_trial_bounds ht hz (Ioo_subset_Icc_self hi') hi''.le hi le_rfl).2.2
    exact (mul_le_mul_iff_right₀ (sub_pos.mpr hi.2)).mp (hl.le.trans h₂)

end Continuity

end StructureCompetition.CubicTransition
