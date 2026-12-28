module
public import RollingFourier.JointChecks

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open MeasureTheory Finset OriginalOuter
open scoped ENNReal
noncomputable section
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

lemma law_fiber_probability (w : A → ℝ) (x : A → ℤ)
    (hw : ∀ a, 0 ≤ w a) (hm : ∑ a, w a = 1) (z : ℤ) :
    (lawPMF w hw hm).toMeasure.real {a | x a = z} = OriginalOuter.atom w x z := by
  classical
  have H := law_integral w hw hm ({a | x a = z}.indicator (fun _ => (1:ℝ)))
  rw [integral_indicator_const _ (Set.toFinite _).measurableSet,smul_eq_mul,mul_one] at H
  rw [H]
  unfold OriginalOuter.atom
  apply sum_congr rfl
  intro a _
  by_cases h : x a = z <;> simp [Set.indicator,h]

lemma law_singleton_probability (w : A → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hm : ∑ a, w a = 1) (a : A) :
    (lawPMF w hw hm).toMeasure.real {a} = w a := by
  rw [measureReal_def,PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
  simp [lawPMF,ENNReal.toReal_ofReal,hw]

/-- For any b+1 distinct proposal positions, the chance that all their
actual integer values coincide is at most cap^b. This is the exact
equal-position probability used in ROLLING-POOLS §4 multiplicity check. -/
theorem iid_all_equal_tail (w : A → ℝ) (x : A → ℤ)
    (hw : ∀ a, 0 ≤ w a) (hm : ∑ a, w a = 1)
    (cap : ℝ) (_hcap0 : 0 ≤ cap) (hcap : ∀ z, OriginalOuter.atom w x z ≤ cap)
    (b : ℕ) :
    (Measure.pi (fun _ : Fin (b+1) => (lawPMF w hw hm).toMeasure)).real
      {ω | ∀ i, x (ω i) = x (ω 0)} ≤ cap^b := by
  classical
  let μ := (lawPMF w hw hm).toMeasure
  let ν := Measure.pi (fun _ : Fin (b+1) => μ)
  have : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  let F := fun a : A => Set.univ.pi (fun i : Fin (b+1) => if i = 0 then {a} else {j | x j = x a})
  have hsub : {ω : Fin (b+1) → A | ∀ i, x (ω i) = x (ω 0)} ⊆ ⋃ a ∈ (univ : Finset A), F a := by
    intro ω hω
    apply Set.mem_iUnion.2
    refine ⟨ω 0,Set.mem_iUnion.2 ⟨mem_univ _,?_⟩⟩
    intro i _
    by_cases hi : i = 0
    · simp [hi]
    · simp [hi,hω i]
  have hF (a : A) : ν.real (F a) = w a * (OriginalOuter.atom w x (x a))^b := by
    unfold ν F
    rw [measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
    rw [← Finset.mul_prod_erase _ _ (mem_univ (0:Fin (b+1)))]
    simp only [ite_true]
    change μ.real {a} * _ = _
    rw [law_singleton_probability w hw hm a]
    have he (i : Fin (b+1)) (hi : i ∈ univ.erase 0) :
        (μ (if i = 0 then {a} else {j | x j = x a})).toReal =
          OriginalOuter.atom w x (x a) := by
      rw [ite_eq_right (ne_of_mem_erase hi)]
      exact law_fiber_probability w x hw hm (x a)
    rw [prod_congr rfl he,prod_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    simp
  change ν.real _ ≤ _
  calc
    _ ≤ ν.real (⋃ a ∈ (univ : Finset A), F a) := measureReal_mono hsub (measure_ne_top ν _)
    _ ≤ ∑ a, ν.real (F a) := measureReal_biUnion_finset_le _ _
    _ = ∑ a, w a * (OriginalOuter.atom w x (x a))^b := by simp_rw [hF]
    _ ≤ ∑ a, w a * cap^b := sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun i _ => by
        split
        · exact hw _
        · exact le_rfl) (hcap _) b) (hw a)
    _ = _ := by rw [← sum_mul,hm,one_mul]

/-- Uniform multiplicity check for the supplied full proposal list:
union over all b+1-position subsets. The binomial factor is exact,
and the atom factor is cap^b, as in the original occupancy bound. -/
theorem multiplicity_union (w : A → ℝ) (x : A → ℤ)
    (hw : ∀ a, 0 ≤ w a) (hm : ∑ a, w a = 1)
    (cap : ℝ) (hcap0 : 0 ≤ cap) (hcap : ∀ z, OriginalOuter.atom w x z ≤ cap)
    (N b : ℕ) :
    (Measure.pi (fun _ : Fin N => (lawPMF w hw hm).toMeasure)).real
      {ω | ∃ S : Finset (Fin N), S.card = b+1 ∧ ∃ z : ℤ, ∀ i ∈ S, x (ω i) = z} ≤
      (N.choose (b+1):ℝ)*cap^b := by
  classical
  let p := lawPMF w hw hm
  let μ := Measure.pi (fun _ : Fin N => p.toMeasure)
  let F := fun S : Finset (Fin N) => {ω : Fin N → A | ∃ z : ℤ, ∀ i ∈ S, x (ω i) = z}
  let K := (univ : Finset (Fin N)).powersetCard (b+1)
  have hsub : {ω : Fin N → A | ∃ S : Finset (Fin N), S.card = b+1 ∧ ∃ z : ℤ, ∀ i ∈ S, x (ω i) = z} ⊆
      ⋃ S ∈ K, F S := by
    rintro ω ⟨S,hcard,z,hz⟩
    exact Set.mem_iUnion.2 ⟨S,Set.mem_iUnion.2 ⟨mem_powersetCard.2 ⟨subset_univ _,hcard⟩,z,hz⟩⟩
  have hbound (S : Finset (Fin N)) (hS : S ∈ K) : μ.real (F S) ≤ cap^b := by
    have hcard := (mem_powersetCard.1 hS).2
    let eqv : S ≃ Fin (b+1) := Fintype.equivFinOfCardEq (by simpa using hcard)
    let e : Fin (b+1) → Fin N := fun i => (eqv.symm i).val
    have he : Function.Injective e := Subtype.val_injective.comp eqv.symm.injective
    have hmap := iid_sublist_map p N (b+1) e he
    have hset : F S ⊆ (fun ω i => ω (e i)) ⁻¹'
        {ω : Fin (b+1) → A | ∀ i, x (ω i) = x (ω 0)} := by
      rintro ω ⟨z,hz⟩ i
      exact (hz _ (eqv.symm i).property).trans (hz _ (eqv.symm 0).property).symm
    refine (measureReal_mono hset (measure_ne_top μ _)).trans ?_
    rw [measureReal_def,← Measure.map_apply (Measurable.of_eval fun i => measurable_pi_apply (e i))
      (Set.toFinite _).measurableSet,hmap]
    exact iid_all_equal_tail w x hw hm cap hcap0 hcap b
  change μ.real _ ≤ _
  calc
    _ ≤ μ.real (⋃ S ∈ K, F S) := measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ S ∈ K, μ.real (F S) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ K, cap^b := sum_le_sum hbound
    _ = _ := by simp [K,card_powersetCard]

end
end MultiplicationBudget.RollingFourier
