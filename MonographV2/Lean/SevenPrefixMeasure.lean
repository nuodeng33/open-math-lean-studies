import SevenAnchorLaw
open Set MeasureTheory
open scoped ENNReal
namespace ChapterSixVolume
noncomputable section

/-- Descending-coordinate sample space as iterated products. This
representation exposes each genuine conditional Fubini step. -/
def DescPrefix : ℕ→Type
  | 0 => PUnit
  | n+1 => DescPrefix n × ℝ

instance descPrefixMeasurable (n : ℕ) : MeasurableSpace (DescPrefix n) := by
  induction n with
  | zero => change MeasurableSpace PUnit; infer_instance
  | succ n ih => change MeasurableSpace (DescPrefix n × ℝ); letI := ih; infer_instance

noncomputable def descPrefixLaw (ν : ℕ→Measure ℝ) : (n:ℕ)→Measure (DescPrefix n)
  | 0 => Measure.dirac PUnit.unit
  | n+1 => (descPrefixLaw ν n).prod (ν n)

def descPrefixGood (δ : (n:ℕ)→DescPrefix n→ℝ) (r : ℕ→ℝ) : (n:ℕ)→Set (DescPrefix n)
  | 0 => Set.univ
  | n+1 => {x | x.1∈descPrefixGood δ r n ∧ |x.2+δ n x.1|≤r n}

theorem descPrefixGood_measurable (δ : (n:ℕ)→DescPrefix n→ℝ) (r:ℕ→ℝ)
    (hδ : ∀ n, Measurable (δ n)) (n:ℕ) : MeasurableSet (descPrefixGood δ r n) := by
  induction n with
  | zero => exact MeasurableSet.univ
  | succ n ih =>
    change MeasurableSet {x : DescPrefix n × ℝ | x.1∈descPrefixGood δ r n ∧ |x.2+δ n x.1|≤r n}
    exact (measurable_fst ih).inter
      (measurableSet_le (continuous_abs.measurable.comp (measurable_snd.add ((hδ n).comp measurable_fst))) measurable_const)

def descProduct (p : ℕ→ℝ≥0∞) : ℕ→ℝ≥0∞
  | 0 => 1
  | n+1 => p n * descProduct p n

/-- Product lower bound from conditional sections, with no independence
assumption on the successive success events. Each row may use either
uniform or sign measure; only the *next* coordinate law is fixed. -/
theorem descPrefix_lower (ν : ℕ→Measure ℝ) [∀ n, SFinite (ν n)]
    (δ : (n:ℕ)→DescPrefix n→ℝ) (r:ℕ→ℝ) (p:ℕ→ℝ≥0∞)
    (hδ : ∀ n, Measurable (δ n))
    (hsec : ∀ n x, x∈descPrefixGood δ r n → p n ≤ ν n (test (δ n x) (r n)))
    (n:ℕ) : descProduct p n ≤ descPrefixLaw ν n (descPrefixGood δ r n) := by
  induction n with
  | zero =>
    change (1:ℝ≥0∞) ≤ Measure.dirac (PUnit.unit : DescPrefix 0) Set.univ
    rw [Measure.dirac_apply_of_mem (Set.mem_univ (PUnit.unit : DescPrefix 0))]
  | succ n ih =>
    change p n * descProduct p n ≤ ((descPrefixLaw ν n).prod (ν n))
      {x : DescPrefix n × ℝ | x.1∈descPrefixGood δ r n ∧ |x.2+δ n x.1|≤r n}
    have hmul : p n * descProduct p n ≤ p n * descPrefixLaw ν n (descPrefixGood δ r n) := by gcongr
    apply hmul.trans
    apply conditional_lower (descPrefixLaw ν n) (ν n) (descPrefixGood δ r n) _
      (descPrefixGood_measurable δ r hδ n) (descPrefixGood_measurable δ r hδ (n+1)) (p n)
    intro x hx
    have heq : (Prod.mk x) ⁻¹' descPrefixGood δ r (n+1) = test (δ n x) (r n) := by
      ext y
      change (x∈descPrefixGood δ r n ∧ |y+δ n x|≤r n) ↔ |y+δ n x|≤r n
      simp only [hx,true_and]
    rw [heq]
    exact hsec n x hx

#print axioms descPrefixGood_measurable
#print axioms descPrefix_lower
end
end ChapterSixVolume
