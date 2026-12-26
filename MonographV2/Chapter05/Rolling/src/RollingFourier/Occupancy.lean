module
public import RollingFourier.SupportCount

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open MeasureTheory ProbabilityTheory Finset OriginalOuter WeightedSinc
open scoped ENNReal
noncomputable section

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- The mass of any list of b pivot values is at most b times the
maximum atom. Repeated representatives are allowed. -/
theorem representative_mass (w : A → ℝ) (x : A → ℤ)
    (hw : ∀ a, 0 ≤ w a) (hm : ∑ a, w a = 1)
    (cap : ℝ) (hcap : ∀ z, OriginalOuter.atom w x z ≤ cap)
    (b : ℕ) (g : Fin b → A) :
    (lawPMF w hw hm).toMeasure.real {a | ∃ i, x a = x (g i)} ≤ (b:ℝ)*cap := by
  classical
  rw [show {a | ∃ i, x a = x (g i)} = ⋃ i ∈ (univ : Finset (Fin b)), {a | x a = x (g i)} by
    ext a; simp]
  apply (measureReal_biUnion_finset_le univ _).trans
  calc
    _ ≤ ∑ _ : Fin b, cap := sum_le_sum fun i _ =>
      (law_fiber_probability w x hw hm (x (g i))).trans_le (hcap _)
    _ = _ := by simp

/-- Fixed representative positions: after revealing b representatives,
the remaining k independent positions have values among them with
probability at most (b*cap)^k. This is obtained by summing the actual
cylinders over the first b draws, not by assuming later draws are
independent conditional on an event involving their values. -/
theorem representative_occupancy (w : A → ℝ) (x : A → ℤ)
    (hw : ∀ a, 0 ≤ w a) (hm : ∑ a, w a = 1)
    (cap : ℝ) (_hcap0 : 0 ≤ cap) (hcap : ∀ z, OriginalOuter.atom w x z ≤ cap)
    (b k : ℕ) :
    (Measure.pi (fun _ : Fin b ⊕ Fin k => (lawPMF w hw hm).toMeasure)).real
      {ω | ∀ j : Fin k, ∃ i : Fin b, x (ω (Sum.inr j)) = x (ω (Sum.inl i))} ≤
      ((b:ℝ)*cap)^k := by
  classical
  let μ := (lawPMF w hw hm).toMeasure
  let ν := Measure.pi (fun _ : Fin b ⊕ Fin k => μ)
  let F := fun g : Fin b → A =>
    Set.univ.pi (fun i : Fin b ⊕ Fin k =>
      Sum.elim (fun j => {g j}) (fun _ => {a | ∃ j, x a = x (g j)}) i)
  have : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  have hsub : {ω : Fin b ⊕ Fin k → A | ∀ j : Fin k, ∃ i : Fin b,
      x (ω (Sum.inr j)) = x (ω (Sum.inl i))} ⊆ ⋃ g ∈ (univ : Finset (Fin b → A)), F g := by
    intro ω hω
    apply Set.mem_iUnion.2
    refine ⟨fun i => ω (Sum.inl i),Set.mem_iUnion.2 ⟨mem_univ _,?_⟩⟩
    intro i _
    cases i with
    | inl i => simp
    | inr i => exact hω i
  have hF (g : Fin b → A) :
      ν.real (F g) = (sampleWeight w b g)* (μ.real {a | ∃ i, x a = x (g i)})^k := by
    unfold ν F
    rw [measureReal_def,Measure.pi_pi,ENNReal.toReal_prod,Fintype.prod_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr]
    have hleft : (∏ i : Fin b, (μ {g i}).toReal) = sampleWeight w b g := by
      unfold sampleWeight
      apply prod_congr rfl
      intro i _
      exact law_singleton_probability w hw hm _
    rw [hleft,prod_const,card_univ,Fintype.card_fin]
    rfl
  change ν.real _ ≤ _
  calc
    _ ≤ ν.real (⋃ g ∈ (univ : Finset (Fin b → A)), F g) :=
      measureReal_mono hsub (measure_ne_top ν _)
    _ ≤ ∑ g, ν.real (F g) := measureReal_biUnion_finset_le _ _
    _ = ∑ g, sampleWeight w b g * (μ.real {a | ∃ i, x a = x (g i)})^k := by simp_rw [hF]
    _ ≤ ∑ g, sampleWeight w b g * ((b:ℝ)*cap)^k := sum_le_sum fun g _ =>
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ measureReal_nonneg (representative_mass w x hw hm cap hcap b g) k)
        (sampleWeight_nonneg w b hw g)
    _ = _ := by rw [← sum_mul,sampleWeight_total w b hm,one_mul]

omit [Fintype A] [MeasurableSingletonClass A] in
/-- Independent subfamily indexed by any finite type, notably the
disjoint sum of representatives and all other inspected positions. -/
theorem iid_subfamily_map {I J : Type} [Fintype I] [Fintype J]
    (p : PMF A) (e : I → J) (he : Function.Injective e) :
    (Measure.pi (fun _ : J => p.toMeasure)).map
      (fun ω (i : I) => ω (e i)) = Measure.pi (fun _ : I => p.toMeasure) := by
  let μ := Measure.pi (fun _ : J => p.toMeasure)
  have hInd : iIndepFun (fun (i : J) (ω : J → A) => ω i) μ :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have H := (hInd.precomp he).map_fun_eq_pi_map
    (fun i => (measurable_pi_apply (e i)).aemeasurable)
  change μ.map (fun ω (i : I) => ω (e i)) = _
  rw [H]
  congr
  funext i
  exact (measurePreserving_eval (fun _ : J => p.toMeasure) (e i)).map_eq

/-- Pick b representative indices from precisely b+k inspected
positions. All remaining inspected indices being among those b values
has the same probability bound, by their actual independent subfamily. -/
theorem selected_representatives (w : A → ℝ) (x : A → ℤ)
    (hw : ∀ a, 0 ≤ w a) (hm : ∑ a, w a = 1)
    (cap : ℝ) (hcap0 : 0 ≤ cap) (hcap : ∀ z, OriginalOuter.atom w x z ≤ cap)
    (N b k : ℕ) (S J : Finset (Fin N))
    (hJS : J ⊆ S) (hJ : J.card = b) (hS : S.card = b+k) :
    (Measure.pi (fun _ : Fin N => (lawPMF w hw hm).toMeasure)).real
      {ω | ∀ i ∈ S, ∃ j ∈ J, x (ω i) = x (ω j)} ≤ ((b:ℝ)*cap)^k := by
  classical
  let p := lawPMF w hw hm
  let μ := Measure.pi (fun _ : Fin N => p.toMeasure)
  have hdiff : (S \ J).card = k := by rw [card_sdiff_of_subset hJS,hS,hJ]; omega
  let e₀ : Fin b ≃ J := (Fintype.equivFinOfCardEq (by simpa using hJ)).symm
  let e₁ : Fin k ≃ ↥(S \ J) := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hdiff)).symm
  let e : Fin b ⊕ Fin k → Fin N := Sum.elim (fun i => (e₀ i).val) (fun i => (e₁ i).val)
  have he : Function.Injective e := by
    intro i j h
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (e₀.injective (Subtype.val_injective h))
      | inr j =>
        exfalso
        change (e₀ i).val = (e₁ j).val at h
        exact (mem_sdiff.1 (e₁ j).property).2 (h ▸ (e₀ i).property)
    | inr i =>
      cases j with
      | inl j =>
        exfalso
        change (e₁ i).val = (e₀ j).val at h
        exact (mem_sdiff.1 (e₁ i).property).2 (h.symm ▸ (e₀ j).property)
      | inr j => exact congrArg Sum.inr (e₁.injective (Subtype.val_injective h))
  have hmap := iid_subfamily_map p e he
  have hsub : {ω : Fin N → A | ∀ i ∈ S, ∃ j ∈ J, x (ω i) = x (ω j)} ⊆
      (fun ω i => ω (e i)) ⁻¹' {ω : Fin b ⊕ Fin k → A |
        ∀ j : Fin k, ∃ i : Fin b, x (ω (Sum.inr j)) = x (ω (Sum.inl i))} := by
    intro ω hω j
    obtain ⟨i,hi,heq⟩ := hω (e₁ j).val (mem_sdiff.1 (e₁ j).property).1
    refine ⟨e₀.symm ⟨i,hi⟩,?_⟩
    change x (ω (e₁ j).val) = x (ω (e₀ (e₀.symm ⟨i,hi⟩)).val)
    simpa using heq
  change μ.real _ ≤ _
  refine (measureReal_mono hsub (measure_ne_top μ _)).trans ?_
  rw [measureReal_def,← Measure.map_apply (Measurable.of_eval fun i => measurable_pi_apply (e i))
    (Set.toFinite _).measurableSet,hmap]
  exact representative_occupancy w x hw hm cap hcap0 hcap b k

/-- Any list with at most b different values admits exactly b
representative positions, padded by unused positions if necessary. -/
theorem exists_padded_representatives {I : Type} [DecidableEq I]
    (S : Finset I) (f : I → ℤ) (b : ℕ)
    (hlo : (S.image f).card ≤ b) (hhi : b ≤ S.card) :
    ∃ J ⊆ S, J.card = b ∧ ∀ i ∈ S, ∃ j ∈ J, f i = f j := by
  classical
  have hh (a : S.image f) : ∃ i ∈ S, f i = a.val := mem_image.1 a.property
  choose r hrS hr using hh
  let R := (univ : Finset (S.image f)).image r
  have hRS : R ⊆ S := by
    intro i hi
    obtain ⟨a,_,rfl⟩ := mem_image.1 hi
    exact hrS a
  have hR : R.card ≤ b := card_image_le.trans (by simpa using hlo)
  obtain ⟨J,hRJ,hJS,hcard⟩ := exists_subsuperset_card_eq hRS hR hhi
  refine ⟨J,hJS,hcard,?_⟩
  intro i hi
  let a : S.image f := ⟨f i,mem_image.2 ⟨i,hi,rfl⟩⟩
  exact ⟨r a,hRJ (mem_image.2 ⟨a,mem_univ _,rfl⟩),(hr a).symm⟩

/-- Actual iid small-set occupancy: probability that b+k positions
use at most b distinct integer values is bounded by choosing the
inspected positions, then their b representative positions and
charging each of the other k independent draws b times the atom cap.
For the paper take N=2W, k=15b, so this is at most
choose(2W,16b)*2^(16b)*(b*cap)^(15b). -/
theorem small_set_occupancy (w : A → ℝ) (x : A → ℤ)
    (hw : ∀ a, 0 ≤ w a) (hm : ∑ a, w a = 1)
    (cap : ℝ) (hcap0 : 0 ≤ cap) (hcap : ∀ z, OriginalOuter.atom w x z ≤ cap)
    (N b k : ℕ) :
    (Measure.pi (fun _ : Fin N => (lawPMF w hw hm).toMeasure)).real
      {ω | ∃ S : Finset (Fin N), S.card = b+k ∧ (S.image (fun i => x (ω i))).card ≤ b} ≤
      (N.choose (b+k):ℝ)*((b+k).choose b:ℝ)*((b:ℝ)*cap)^k := by
  classical
  let μ := Measure.pi (fun _ : Fin N => (lawPMF w hw hm).toMeasure)
  let K := (univ : Finset (Fin N)).powersetCard (b+k)
  let F := fun S : Finset (Fin N) =>
    {ω : Fin N → A | (S.image (fun i => x (ω i))).card ≤ b}
  have hsub : {ω : Fin N → A | ∃ S : Finset (Fin N),
        S.card = b+k ∧ (S.image (fun i => x (ω i))).card ≤ b} ⊆
      ⋃ S ∈ K, F S := by
    rintro ω ⟨S,hcard,hb⟩
    exact Set.mem_iUnion.2 ⟨S,Set.mem_iUnion.2 ⟨mem_powersetCard.2 ⟨subset_univ _,hcard⟩,hb⟩⟩
  have hF (S : Finset (Fin N)) (hS : S ∈ K) :
      μ.real (F S) ≤ ((b+k).choose b:ℝ)*((b:ℝ)*cap)^k := by
    have hcard := (mem_powersetCard.1 hS).2
    let G := fun J : Finset (Fin N) =>
      {ω : Fin N → A | ∀ i ∈ S, ∃ j ∈ J, x (ω i) = x (ω j)}
    have hSF : F S ⊆ ⋃ J ∈ S.powersetCard b, G J := by
      intro ω hω
      obtain ⟨J,hJS,hJ,hcov⟩ := exists_padded_representatives S (fun i => x (ω i)) b
        hω (by omega)
      exact Set.mem_iUnion.2 ⟨J,Set.mem_iUnion.2 ⟨mem_powersetCard.2 ⟨hJS,hJ⟩,hcov⟩⟩
    calc
      _ ≤ μ.real (⋃ J ∈ S.powersetCard b, G J) := measureReal_mono hSF (measure_ne_top μ _)
      _ ≤ ∑ J ∈ S.powersetCard b, μ.real (G J) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _ ∈ S.powersetCard b, ((b:ℝ)*cap)^k := by
        apply sum_le_sum
        intro J hJ
        obtain ⟨hJS,hJc⟩ := mem_powersetCard.1 hJ
        exact selected_representatives w x hw hm cap hcap0 hcap N b k S J hJS hJc hcard
      _ = _ := by simp [card_powersetCard,hcard]
  change μ.real _ ≤ _
  calc
    _ ≤ μ.real (⋃ S ∈ K, F S) := measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ S ∈ K, μ.real (F S) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ K, ((b+k).choose b:ℝ)*((b:ℝ)*cap)^k := sum_le_sum hF
    _ = _ := by simp [K,card_powersetCard,mul_assoc]

end
end MultiplicationBudget.RollingFourier
