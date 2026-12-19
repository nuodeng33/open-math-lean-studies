module

public import Nonradial

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace
namespace Dictionary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}

def ray (lam : ℝ) (u : Dir E) : Set E := {y | lam < ‖y‖ ∧ (u : E) = direction y}

theorem pad [Nonempty (Dir E)] (A : Finset (Dir E)) (hm : A.card ≤ m) :
    ∃ U : Dict E m, ∀ u ∈ A, ∃ i, U i = u := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := ↥A) (β := Fin m) (by simpa using hm)
  refine ⟨Function.extend e (fun u : ↥A => u.val) (fun _ => Classical.arbitrary _), ?_⟩
  intro u hu
  exact ⟨e ⟨u,hu⟩, e.injective.extend_apply _ _ ⟨u,hu⟩⟩

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {A : Finset (Dir E)}

theorem ray_measurable (hl : 0 < lam) (u : Dir E) : MeasurableSet (ray lam u) := by
  have he : ray lam u = {y : E | lam < ‖y‖} ∩ {y | ‖y‖ • (u : E) = y} := by
    ext y
    constructor
    · rintro ⟨hy,h⟩
      exact ⟨hy, by change ‖y‖ • (u : E) = y; rw [h, dir_scale (hl.trans hy)]⟩
    rintro ⟨hy,h⟩
    change ‖y‖ • (u : E) = y at h
    exact ⟨hy, (inv_smul_smul₀ (hl.trans hy).ne' (u : E)).symm.trans
      (congrArg (fun x : E => ‖y‖⁻¹ • x) h)⟩
  rw [he]
  exact (isOpen_lt continuous_const continuous_norm).measurableSet.inter
    (isClosed_eq (continuous_norm.smul continuous_const) continuous_id).measurableSet

/-- A list of positive-mass directions exhausting the high-amplitude event a.s.
    No discreteness is required for the radii or the law below the threshold. -/
def ActiveRays (lam : ℝ) (μ : Measure E) (A : Finset (Dir E)) : Prop :=
  (∀ᵐ y ∂μ, lam < ‖y‖ → ∃ u ∈ A, (u : E) = direction y) ∧
  ∀ u ∈ A, 0 < μ (ray lam u)

def FitsBudget (lam : ℝ) (μ : Measure E) (m : ℕ) : Prop :=
  ∃ A : Finset (Dir E), ActiveRays lam μ A ∧ A.card ≤ m

theorem ActiveRays.mem_iff (ha : ActiveRays lam μ A) (u : Dir E) :
    u ∈ A ↔ 0 < μ (ray lam u) := by
  refine ⟨ha.2 u,fun hu => ?_⟩
  obtain ⟨y,h,h'⟩ := ((frequently_ae_mem_iff.mpr hu.ne').and_eventually ha.1).exists
  obtain ⟨v,hv,he⟩ := h' h.1
  exact (Subtype.ext (he.trans h.2.symm) : v = u) ▸ hv

theorem fits_of_benchmark (hl : 0 < lam) (hμ : Moment μ)
    (he : benchmark lam μ = objective lam μ U) : FitsBudget lam μ m := by
  classical
  let A := Finset.univ.image U
  let B := A.filter fun u => 0 < μ (ray lam u)
  refine ⟨B, ⟨?_, fun u hu => (Finset.mem_filter.mp hu).2⟩,
    (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp))⟩
  have h : ∀ᵐ y ∂μ, ∀ i, y ∈ ray lam (U i) → 0 < μ (ray lam (U i)) := by
    apply ae_all_iff.mpr
    intro i
    by_cases hi : 0 < μ (ray lam (U i))
    · exact Eventually.of_forall fun _ _ => hi
    have hn := nonpos_iff_eq_zero.mp (not_lt.mp hi)
    exact (ae_iff.mpr (show μ {y | ¬ (y ∉ ray lam (U i))} = 0 by simpa using hn) :
      ∀ᵐ y ∂μ, y ∉ ray lam (U i)).mono fun _ hy he => (hy he).elim
  filter_upwards [(benchmark_eq_iff hl hμ).mp he, h] with y hy hp hgt
  obtain ⟨i,hi⟩ := hy hgt
  exact ⟨U i, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i),
    hp i ⟨hgt,hi⟩⟩, hi⟩

theorem covers_iff (hl : 0 < lam) (hμ : Moment μ) (ha : ActiveRays lam μ A) :
    benchmark lam μ = objective lam μ U ↔ ∀ u ∈ A, ∃ i, U i = u := by
  rw [benchmark_eq_iff hl hμ]
  constructor
  · intro h u hu
    obtain ⟨y,hy,hy'⟩ := ((frequently_ae_mem_iff.mpr (ha.2 u hu).ne').and_eventually h).exists
    obtain ⟨i,hi⟩ := hy' hy.1
    exact ⟨i,Subtype.ext (hi.trans hy.2.symm)⟩
  intro h
  filter_upwards [ha.1] with y hy hgt
  obtain ⟨u,hu,he⟩ := hy hgt
  obtain ⟨i,hi⟩ := h u hu
  exact ⟨i,by rw [hi, he]⟩

theorem live_iff (hl : 0 < lam) (hμ : Moment μ) (ha : ActiveRays lam μ A)
    (he : benchmark lam μ = objective lam μ U) (j : Fin m) :
    Live lam μ U j ↔ U j ∈ A := by
  constructor
  · rintro ⟨B,_,hp,hB⟩
    obtain ⟨y,hy,hy'⟩ := ((frequently_ae_mem_iff.mpr hp.ne').and_eventually
      (((benchmark_eq_iff hl hμ).mp he).and ha.1)).exists
    obtain ⟨z,hz,hj⟩ := hB y hy
    obtain ⟨hgt,hdir⟩ := used_on_ray hl hz ((radial_iff hl).mpr hy'.1) j hj
    obtain ⟨u,hu,he⟩ := hy'.2 hgt
    exact (Subtype.ext (he.trans hdir.symm) : u = U j) ▸ hu
  intro hj
  refine ⟨ray lam (U j), ray_measurable hl _, ha.2 _ hj, ?_⟩
  rintro y ⟨hy,h⟩
  exact ⟨_, (high_single hl hy j h).1, by simp [hy]⟩

/-- Theorem 1, finite-ray alternative, including arbitrary padding and duplicates. -/
theorem finite_activity [Nonempty (Dir E)] (hl : 0 < lam) (hμ : Moment μ)
    (ha : ActiveRays lam μ A) (hm : A.card ≤ m) :
    (∃ U : Dict E m, Optimal lam μ U ∧ objective lam μ U = benchmark lam μ) ∧
    ∀ U : Dict E m, (Optimal lam μ U ↔ ∀ u ∈ A, ∃ j, U j = u) ∧
      (Optimal lam μ U → objective lam μ U = benchmark lam μ ∧
        ∀ j, Live lam μ U j ↔ U j ∈ A) := by
  obtain ⟨V,hV⟩ := pad A hm
  have hv := (covers_iff hl hμ ha).mpr hV
  have h (U : Dict E m) : Optimal lam μ U ↔ benchmark lam μ = objective lam μ U :=
    ⟨fun hu => le_antisymm (benchmark_le hl hμ) ((hu V).trans_eq hv.symm),
      fun he _ => he.symm.trans_le (benchmark_le hl hμ)⟩
  exact ⟨⟨V,(h V).mpr hv,hv.symm⟩, fun U =>
    ⟨(h U).trans (covers_iff hl hμ ha), fun hu =>
      ⟨((h U).mp hu).symm, live_iff hl hμ ha ((h U).mp hu)⟩⟩⟩

/-- Theorem 1, complementary alternative, including diffuse high-direction laws. -/
theorem excess_activity [FiniteDimensional ℝ E] (hl : 0 < lam) (hμ : Moment μ)
    (hn : ¬ FitsBudget lam μ m) (hu : Optimal lam μ U) :
    benchmark lam μ < objective lam μ U ∧ Function.Injective U ∧ ∀ j, Required lam μ U j := by
  have h := lt_of_le_of_ne (benchmark_le (U := U) hl hμ) (fun he => hn (fits_of_benchmark hl hμ he))
  exact ⟨h, nonradial_activity hl hμ hu h⟩

end Dictionary
