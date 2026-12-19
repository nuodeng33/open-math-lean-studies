module

public import PolyCells

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace
namespace Dictionary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}

variable [MeasurableSpace E] [BorelSpace E] {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → E} {ν : Measure Ω} [IsFiniteMeasure ν]

/-- Positive mass of a literal sample event and of the same atom on it.
The observation set B can be pulled back and intersected with the event A,
so this retains the event information even when X has collisions. -/
def UsedOn (lam : ℝ) (X : Ω → E) (ν : Measure Ω) (A : Set Ω) (U : Dict E m) (j : Fin m) :=
  ∃ B : Set E, MeasurableSet B ∧ 0 < ν (A ∩ X ⁻¹' B) ∧
    ∀ y ∈ B, ∃ z, Minimizes lam y U z ∧ 0 < z j

omit [IsFiniteMeasure ν] in
theorem UsedOn.live {A : Set Ω} {j : Fin m} (hX : Measurable X) (h : UsedOn lam X ν A U j) :
    Live lam (ν.map X) U j := by
  obtain ⟨B,hB,hp,h⟩ := h
  exact ⟨B,hB,by rw [Measure.map_apply hX hB]; exact hp.trans_le (measure_mono inter_subset_right),h⟩

theorem positive_guard (lam : ℝ) (U : Dict E m) (J : Finset (Fin m)) (j : Fin m) :
    MeasurableSet {y | 0 < extend J (weights lam y U J) j} := by
  by_cases hj : j ∈ J
  · simp only [extend,dif_pos hj]
    exact (isOpen_lt continuous_const
      (gate_cont lam U ⟨J,.inl ⟨j,hj⟩⟩)).measurableSet
  simp [extend,hj]

theorem no_use_ae {A : Set Ω} {j : Fin m} (hl : 0 < lam)
    (hn : ¬ UsedOn lam X ν A U j) (p : Pattern m) (J : Finset (Fin m))
    (hJ : ∀ y ∈ cell lam U p, Accept lam y U J) :
    ∀ᵐ ω ∂ν, ω ∈ A → X ω ∈ cell lam U p → ¬ 0 < extend J (weights lam (X ω) U J) j := by
  let B := cell lam U p ∩ {y | 0 < extend J (weights lam y U J) j}
  have hb : MeasurableSet B := (cell_meas lam U p).inter (positive_guard lam U J j)
  have h0 : ν (A ∩ X ⁻¹' B) = 0 := by
    by_contra h
    exact hn ⟨B,hb,pos_iff_ne_zero.mpr h,fun y hy =>
      ⟨_,accept_minimizes hl (hJ y hy.1),hy.2⟩⟩
  exact ae_iff.mpr (measure_mono_null (fun ω hω => by
    exact by_contra fun hn' => hω (fun hA hc hz => hn' ⟨hA,hc,hz⟩)) h0)

/-- A strict budget beats the integral penalty for omitting an entire
    cap. The witness is live *on the indicated event*, not merely present. -/
theorem force_atom (hl : 0 < lam) (hX : Measurable X) (hm : Moment (ν.map X))
    {A : Set Ω} (hA : MeasurableSet A) (P : Fin m → Prop) {g : ℝ}
    (hg : ∀ ω ∈ A, ∀ z, Minimizes lam (X ω) U z → (∀ j, 0 < z j → ¬ P j) →
      g ≤ loss lam (X ω) U - radial lam ‖X ω‖)
    (hb : objective lam (ν.map X) U - benchmark lam (ν.map X) < ν.real A * g) :
    ∃ j, P j ∧ UsedOn lam X ν A U j := by
  classical
  by_contra hn
  obtain ⟨J,hJ⟩ := choose_support hl U
  have he : ∀ᵐ ω ∂ν, ∀ p j, P j → ω ∈ A → X ω ∈ cell lam U p →
      ¬ 0 < extend (J p) (weights lam (X ω) U (J p)) j :=
    ae_all_iff.mpr fun p => ae_all_iff.mpr fun j => ae_all_iff.mpr fun hp =>
      no_use_ae hl (fun h => hn ⟨j,hp,h⟩) p (J p) (hJ p)
  let f := fun y => loss lam y U - radial lam ‖y‖
  have hi : Integrable f (ν.map X) := (integrable_loss hl hm U).sub (integrable_radial hl hm)
  have he' : ∀ᵐ ω ∂ν, A.indicator (fun _ => g) ω ≤ (f ∘ X) ω := by
    filter_upwards [he] with ω hω
    by_cases h : ω ∈ A
    · rw [indicator_of_mem h]
      obtain ⟨p,hp,_⟩ := cell_unique lam U (X ω)
      exact hg ω h _ (accept_minimizes hl (hJ p _ hp)) (fun j hj hP => hω p j hP h hp hj)
    rw [indicator_of_notMem h]
    exact sub_nonneg.mpr (radial_bound hl)
  have hh := integral_mono_ae ((integrable_const _).indicator hA)
    (hi.comp_measurable hX) he'
  rw [integral_indicator_const _ hA,smul_eq_mul] at hh
  apply hb.not_ge
  refine hh.trans_eq ?_
  exact (integral_map hX.aemeasurable hi.aestronglyMeasurable).symm.trans
    (integral_sub (integrable_loss hl hm U) (integrable_radial hl hm))

#print axioms force_atom
end Dictionary
