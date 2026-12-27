module

public import StructureCompetition.SharedReadout.LeadingUpper
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Uniform weighted mass covered by one competitor

A compactness argument on a truncated angle interval controls the
derivative of the cumulative mass at all possible intermediate points.
The comparison is uniform over all readout spaces and all choices of
a minimizing angle. No disjointness of the covered arcs is assumed.
See SHARED-READOUT.md §2, lines 83–112.
-/

@[expose] public section
namespace StructureCompetition.SharedReadout
open Real Set
noncomputable section

private lemma angle_zero {t c a : ℝ} (ha : 0 < a) (ht : t ∈ Icc a (π-a))
    (hc : c ∈ Icc (0:ℝ) π) (hs : sin (t-c) = 0) : t = c := by
  rcases lt_trichotomy t c with h|h|h
  · exact False.elim ((sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr h)
      (by linarith [ht.1,hc.2])).ne hs)
  · exact h
  · exact False.elim ((sin_pos_of_pos_of_lt_pi (sub_pos.mpr h)
      (by linarith [ht.2,hc.1])).ne' hs)

private lemma uniform_sinc {g ψ : ℝ → ℝ} (hg : Continuous g) (hp : Continuous ψ)
    (hn : ∀ t, 0 ≤ ψ t) (n : ℕ) {δ a ε : ℝ} (hd : 0 < δ) (ha : 0 < a) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Icc a (π-a), ∀ c ∈ Icc (0:ℝ) π, ∀ u ∈ uIcc c t,
      ∀ d ∈ Icc δ 1, ∀ η ∈ Ico (0:ℝ) r, d * |sin (t-c)| ≤ η → g t ≤ d + n * η →
      g u * ψ u ≤ d * |sinc (t-c)| * (ψ c + ε) := by
  let K := Icc a (π-a) ×ˢ Icc (0:ℝ) π ×ˢ Icc (0:ℝ) π ×ˢ Icc δ 1
  let P := fun z : ℝ × ℝ × ℝ × ℝ =>
    dist z.2.1 z.2.2.1 ≤ dist z.2.1 z.1
  let Q := fun z : ℝ × ℝ × ℝ × ℝ =>
    z.2.2.2 * |sinc (z.1-z.2.1)| * (ψ z.2.1 + ε) ≤ g z.2.2.1 * ψ z.2.2.1
  let R := fun z : ℝ × ℝ × ℝ × ℝ =>
    max (z.2.2.2 * |sin (z.1-z.2.1)|) ((g z.1-z.2.2.2) / ((n:ℝ)+1))
  have hK : IsCompact K :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hP : IsClosed {z | P z} :=
    isClosed_le (continuous_snd.fst.dist continuous_snd.snd.fst)
      (continuous_snd.fst.dist continuous_fst)
  have hQ : IsClosed {z | Q z} :=
    isClosed_le ((continuous_snd.snd.snd.mul
      (continuous_sinc.comp (continuous_fst.sub continuous_snd.fst)).abs).mul
      ((hp.comp continuous_snd.fst).add continuous_const))
      ((hg.comp continuous_snd.snd.fst).mul (hp.comp continuous_snd.snd.fst))
  have hR : Continuous R :=
    (continuous_snd.snd.snd.mul
      (continuous_sin.comp (continuous_fst.sub continuous_snd.fst)).abs).max
      (((hg.comp continuous_fst).sub continuous_snd.snd.snd).div_const _)
  have hpR : ∀ z ∈ K ∩ {z | P z} ∩ {z | Q z}, 0 < R z := by
    rintro ⟨t,c,u,d⟩ ⟨⟨⟨ht,hc,_,hd'⟩,hu⟩,hb⟩
    change t ∈ Icc a (π-a) at ht
    change c ∈ Icc (0:ℝ) π at hc
    change d ∈ Icc δ 1 at hd'
    change dist c u ≤ dist c t at hu
    change d * |sinc (t-c)| * (ψ c + ε) ≤ g u * ψ u at hb
    have hpos := hd.trans_le hd'.1
    by_contra! h
    have ⟨hs,hs'⟩ := max_le_iff.mp h
    change d * |sin (t-c)| ≤ 0 at hs
    change (g t - d) / ((n:ℝ)+1) ≤ 0 at hs'
    have hz : sin (t-c) = 0 := by
      by_contra hn'
      exact (mul_pos hpos (abs_pos.mpr hn')).not_ge hs
    have htc := angle_zero ha ht hc hz
    subst t
    rw [dist_self] at hu
    have hcu := dist_eq_zero.mp (le_antisymm hu dist_nonneg)
    subst u
    rw [sub_self,sinc_zero,abs_one,mul_one] at hb
    have hgd := (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp hs'
    rw [zero_mul] at hgd
    linarith [mul_le_mul_of_nonneg_right (sub_nonpos.mp hgd) (hn c),mul_pos hpos he]
  have hsep : ∃ r : ℝ, 0 < r ∧ ∀ z ∈ K ∩ {z | P z} ∩ {z | Q z}, r ≤ R z := by
    by_cases h : (K ∩ {z | P z} ∩ {z | Q z}).Nonempty
    · obtain ⟨z,hz,hm⟩ := ((hK.inter_right hP).inter_right hQ).exists_isMinOn h
        hR.continuousOn
      exact ⟨_,hpR z hz,fun _ hw => hm hw⟩
    · exact ⟨1,zero_lt_one,fun z hz => (h ⟨z,hz⟩).elim⟩
  obtain ⟨r,hr,hb⟩ := hsep
  refine ⟨r,hr,?_⟩
  intro t ht c hc u hu d hd' η hη hs hgt
  by_contra! h
  have ht' : t ∈ Icc (0:ℝ) π := ⟨ha.le.trans ht.1,ht.2.trans (sub_le_self _ ha.le)⟩
  have h₁ := hb (t,c,u,d) ⟨⟨⟨ht,hc,uIcc_subset_Icc hc ht' hu,hd'⟩,
    Real.dist_le_of_mem_uIcc left_mem_uIcc hu⟩,h.le⟩
  refine (not_le_of_gt hη.2) (h₁.trans (max_le hs ?_))
  change (g t - d) / ((n:ℝ)+1) ≤ η
  rw [div_le_iff₀ (by positivity)]
  linarith [hη.1]

theorem local_mass {g ψ : ℝ → ℝ} (hg : Continuous g) (hg' : ∀ t, 0 ≤ g t)
    (hp : Continuous ψ) (hn : ∀ t, 0 ≤ ψ t) (n : ℕ)
    {δ a ε : ℝ} (hd : 0 < δ) (ha : 0 < a) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Icc a (π-a), ∀ c ∈ Icc (0:ℝ) π,
      ∀ d ∈ Icc δ 1, ∀ η ∈ Ico (0:ℝ) r, d * |sin (t-c)| ≤ η → g t ≤ d + n * η →
      |mass (fun v => g v * ψ v) t - mass (fun v => g v * ψ v) c| ≤ η * (ψ c + ε) := by
  obtain ⟨r,hr,h⟩ := uniform_sinc hg hp hn n hd ha he
  refine ⟨r,hr,?_⟩
  intro t ht c hc d hd' η hη hs hgt
  obtain ⟨u,hu,hm⟩ := mass_distance (show Continuous (fun v => g v * ψ v) from hg.mul hp)
    (fun v => mul_nonneg (hg' v) (hn v)) c t
  have eq : |sinc (t-c)| * |t-c| = |sin (t-c)| := by
    rw [← abs_mul]
    by_cases h0 : t-c = 0
    · simp [h0]
    rw [sinc_of_ne_zero h0,div_mul_cancel₀ _ h0]
  rw [hm]
  calc
    _ ≤ d * |sinc (t-c)| * (ψ c + ε) * |t-c| :=
      mul_le_mul_of_nonneg_right (h t ht c hc u hu d hd' η hη hs hgt) (abs_nonneg _)
    _ = d * |sin (t-c)| * (ψ c + ε) := by rw [←eq]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (add_nonneg (hn c) he.le)

end
end StructureCompetition.SharedReadout
