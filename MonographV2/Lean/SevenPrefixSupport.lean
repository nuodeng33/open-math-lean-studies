import SevenPrefixMeasure
open Set MeasureTheory
open scoped ENNReal
namespace ChapterSixVolume
noncomputable section

/-- Full original cube support of all previously exposed coordinates. -/
def descPrefixSupport : (n:ℕ)→Set (DescPrefix n)
  | 0 => univ
  | n+1 => descPrefixSupport n ×ˢ Icc (-1:ℝ) 1

theorem descPrefixSupport_measurable (n:ℕ) : MeasurableSet (descPrefixSupport n) := by
  induction n with
  | zero => exact MeasurableSet.univ
  | succ n ih => exact ih.prod measurableSet_Icc

theorem descPrefixLaw_univ (ν : ℕ→Measure ℝ) [∀ n, SFinite (ν n)]
    (hν : ∀ n, ν n univ=1) (n:ℕ) : descPrefixLaw ν n univ=1 := by
  induction n with
  | zero => change Measure.dirac (PUnit.unit : DescPrefix 0) univ=1; exact Measure.dirac_apply_of_mem (mem_univ _)
  | succ n ih =>
    change ((descPrefixLaw ν n).prod (ν n)) (univ : Set (DescPrefix n × ℝ))=1
    rw [← univ_prod_univ,Measure.prod_prod,ih,hν,one_mul]

theorem descPrefixSupport_mass (ν : ℕ→Measure ℝ) [∀ n, SFinite (ν n)]
    (hν : ∀ n, ν n (Icc (-1:ℝ) 1)=1) (n:ℕ) : descPrefixLaw ν n (descPrefixSupport n)=1 := by
  induction n with
  | zero => change Measure.dirac (PUnit.unit : DescPrefix 0) univ=1; exact Measure.dirac_apply_of_mem (mem_univ _)
  | succ n ih =>
    change ((descPrefixLaw ν n).prod (ν n)) (descPrefixSupport n ×ˢ Icc (-1:ℝ) 1)=1
    rw [Measure.prod_prod,ih,hν,one_mul]

theorem descPrefixSupport_ae (ν : ℕ→Measure ℝ) [∀ n, SFinite (ν n)]
    (hνu : ∀ n, ν n univ=1) (hνs : ∀ n, ν n (Icc (-1:ℝ) 1)=1) (n:ℕ) :
    ∀ᵐ x ∂descPrefixLaw ν n, x∈descPrefixSupport n := by
  rw [ae_iff]
  change descPrefixLaw ν n (descPrefixSupport n)ᶜ=0
  have hs := descPrefixSupport_mass ν hνs n
  rw [measure_compl (descPrefixSupport_measurable n) (by rw [hs]; simp),descPrefixLaw_univ ν hνu,hs,tsub_self]

/-- The section inequality need only hold almost everywhere under the
actual prefix law (not for impossible, out-of-cube values). -/
theorem conditional_lower_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite ν] (A : Set α) (B : Set (α × β))
    (hA : MeasurableSet A) (hB : MeasurableSet B) (p : ℝ≥0∞)
    (hsec : ∀ᵐ x ∂μ, x∈A → p≤ν ((Prod.mk x) ⁻¹' B)) : p*μ A≤(μ.prod ν) B := by
  rw [Measure.prod_apply hB]
  calc
    p*μ A = ∫⁻ x, A.indicator (fun _=>p) x ∂μ := by
      rw [lintegral_indicator hA,lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [hsec] with x hx
      by_cases hxa : x∈A
      · simpa only [indicator_of_mem hxa] using hx hxa
      · simp [hxa]

/-- Descending conditional sections only require the published shift
majorant on the previous inputs' actual supported cube. -/
theorem descPrefix_lower_on_support (ν : ℕ→Measure ℝ) [∀ n, SFinite (ν n)]
    (δ : (n:ℕ)→DescPrefix n→ℝ) (r:ℕ→ℝ) (p:ℕ→ℝ≥0∞)
    (hδ : ∀ n, Measurable (δ n))
    (hνu : ∀ n, ν n univ=1) (hνs : ∀ n, ν n (Icc (-1:ℝ) 1)=1)
    (hsec : ∀ n x, x∈descPrefixSupport n → p n ≤ ν n (test (δ n x) (r n)))
    (n:ℕ) : descProduct p n ≤ descPrefixLaw ν n (descPrefixGood δ r n) := by
  induction n with
  | zero =>
    change (1:ℝ≥0∞) ≤ Measure.dirac (PUnit.unit : DescPrefix 0) univ
    rw [Measure.dirac_apply_of_mem (mem_univ _)]
  | succ n ih =>
    change p n * descProduct p n ≤ ((descPrefixLaw ν n).prod (ν n)) (descPrefixGood δ r (n+1))
    have hmul : p n*descProduct p n≤p n*descPrefixLaw ν n (descPrefixGood δ r n) := by gcongr
    apply hmul.trans
    apply conditional_lower_ae _ _ _ _ (descPrefixGood_measurable δ r hδ n)
      (descPrefixGood_measurable δ r hδ (n+1)) (p n)
    filter_upwards [descPrefixSupport_ae ν hνu hνs n] with x hx hgood
    have heq : (Prod.mk x) ⁻¹' descPrefixGood δ r (n+1) = test (δ n x) (r n) := by
      ext y
      change (x∈descPrefixGood δ r n ∧ |y+δ n x|≤r n) ↔ |y+δ n x|≤r n
      simp only [hgood,true_and]
    rw [heq]
    exact hsec n x hx

#print axioms descPrefixSupport_ae
#print axioms descPrefix_lower_on_support
end
end ChapterSixVolume
