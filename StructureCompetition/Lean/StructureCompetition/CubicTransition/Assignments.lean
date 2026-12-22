module

public import StructureCompetition.CubicTransition.Transfer

/-! Empirical distributions when several components are assigned the same cut. -/
@[expose] public section

namespace StructureCompetition.CubicTransition

open Filter Topology Set Spacing CubicMenus

variable {ι : Type*} {n : ℕ} {T : Finset ι}


noncomputable def assignedCDF (T : Finset ι) (f : ι → Fin (n+1)) (x : ℝ) : ℝ :=
  ((T.filter fun i => position (f i) ≤ x).card:ℝ) / T.card

lemma duplicates_error {N M X Y : ℝ} (hM : 0 < M) (hMN : M ≤ N)
    (hx : 0 ≤ X) (hxm : X ≤ M) (hxy : X ≤ Y) (hd : Y-X ≤ N-M) :
    |X/M-Y/N| ≤ 1-M/N := by
  have hN := hM.trans_le hMN
  have hX := mul_le_mul_of_nonneg_left hxm (sub_nonneg.mpr hMN)
  have hY := mul_le_mul_of_nonneg_left hd hM.le
  rw [abs_le]
  constructor
  · field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr hMN) hx,hY]
  · field_simp
    linarith only [mul_le_mul_of_nonneg_left hxy hM.le,hX]

theorem assigned_error (hT : T.Nonempty) (f : ι → Fin (n+1)) (x : ℝ) :
    dist (cutCDF (T.image f) x) (assignedCDF T f x) ≤ 1-((T.image f).card:ℝ)/T.card := by
  let p := fun i : Fin (n+1) => position i ≤ x
  have hf (q : Fin (n+1) → Prop) [DecidablePred q] :
      ((T.image f).filter q).card ≤ (T.filter fun i => q (f i)).card := by
    rw [Finset.filter_image]
    exact Finset.card_image_le
  rw [Real.dist_eq,cutCDF,assignedCDF]
  refine duplicates_error (by exact_mod_cast Finset.card_pos.mpr (hT.image f))
    (Nat.cast_le.mpr Finset.card_image_le) (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (Nat.cast_le.mpr (hf p)) ?_
  have h := hf (fun i => ¬p i)
  have h₁ := Finset.card_filter_add_card_filter_not (s := T.image f) p
  have h₂ := Finset.card_filter_add_card_filter_not (s := T) (fun i => p (f i))
  have hc : (T.filter fun i => p (f i)).card + (T.image f).card ≤
    T.card + ((T.image f).filter p).card := by omega
  have hd := Nat.cast_le (α := ℝ) |>.mpr hc
  simp only [Nat.cast_add,p] at hd
  linarith only [hd]

variable {d k : ℕ → ℕ} {I : ℕ → Type*} {F : ℝ → ℝ}

/-- Repeated labels have asymptotically negligible frequency once
the distinct labels use an asymptotically full budget. -/
theorem assigned_limit (hk : Tendsto k atTop atTop)
    (A : (N : ℕ) → Finset (I N)) (f : (N : ℕ) → I N → Fin (d N+1))
    (hA : ∀ᶠ N in atTop, (A N).Nonempty ∧ (A N).card ≤ k N)
    (hcard : Tendsto (fun N => (((A N).image (f N)).card:ℝ)/k N) atTop (𝓝 1))
    (hF : TendstoUniformly (fun N => cutCDF ((A N).image (f N))) F atTop) :
    Tendsto (fun N => ((A N).card:ℝ)/k N) atTop (𝓝 1) ∧
    TendstoUniformly (fun N => assignedCDF (A N) (f N)) F atTop := by
  have he : Tendsto (fun N => ((A N).card:ℝ)/k N) atTop (𝓝 1) := by
    refine hcard.squeeze' tendsto_const_nhds (Eventually.of_forall fun N =>
      div_le_div_of_nonneg_right (Nat.cast_le.mpr Finset.card_image_le) (Nat.cast_nonneg _)) ?_
    filter_upwards [hA,hk.eventually_gt_atTop 0] with N h hp
    exact (div_le_one (by positivity)).mpr (Nat.cast_le.mpr h.2)
  have hz := (hcard.div he one_ne_zero).const_sub 1
  rw [div_one,sub_self] at hz
  refine ⟨he,Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε hε
  have he' := half_pos hε
  filter_upwards [hA,hk.eventually_gt_atTop 0,hz.eventually_lt_const he',
    Metric.tendstoUniformly_iff.mp hF _ he'] with N ha hp hε' hh x
  simp only [Pi.div_apply] at hε'
  rw [div_div_div_cancel_right₀ (by positivity : (k N:ℝ) ≠ 0)] at hε'
  refine (dist_triangle _ (cutCDF ((A N).image (f N)) x) _).trans_lt ?_
  exact (add_lt_add (hh x) ((assigned_error ha.1 (f N) x).trans_lt hε')).trans_eq
    (add_halves ε)

end StructureCompetition.CubicTransition
