module
public import RollingFourier.RollingTree
public import RollingFourier.EmpiricalJoint

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset MeasureTheory WeightedSinc OriginalOuter
noncomputable section

def frequencySet (M : Law) (stream : ℕ→M.A) (T : ℕ) (δ : ℝ) : Set ℝ :=
  {t | δ≤‖WeightedSinc.fourier (prefixWeight : Fin T→ℝ) (fun i => M.x (stream i.val)) t-M.phi t‖}

def frequencyBad (M : Law) (S : Finset ℕ) (δ η : ℝ) : Set (ℕ→M.A) :=
  ⋃ T∈S, {stream | η≤(volume.restrict (Set.Icc (0:ℝ) 1)).real (frequencySet M stream T δ)}

lemma frequencySet_measurable (M : Law) (stream : ℕ→M.A) (T : ℕ) (δ : ℝ) :
    MeasurableSet (frequencySet M stream T δ) := by
  apply IsClosed.measurableSet
  exact isClosed_le continuous_const ((WeightedSinc.fourier_continuous _ _).sub
    (WeightedSinc.fourier_continuous M.w M.x)).norm

/-- Use chosen actual proposal prefix and exact retained positions. -/
def retainedLevelOfSuccess (M : Law) (stream : ℕ→M.A) (T : ℕ) (S : Finset (Fin T))
    (hp : 0<S.card) (Z : ℕ) (hT : T=S.card+Z)
    (prefixes : Finset ℕ) (hprefix : T∈prefixes) (δ s η : ℝ) (hδ : 0≤δ) (hs : 0<s)
    (hgood : stream∉frequencyBad M prefixes δ η) : RetainedLevel M where
  T := T
  S := S
  pos := hp
  rejected := Z
  length_eq := hT
  sample := fun i=>M.x (stream i.val)
  bad := frequencySet M stream T δ
  δ := δ
  s := s
  η := η
  measurable := frequencySet_measurable M stream T δ
  exceptional := by
    apply le_of_lt
    apply lt_of_not_ge
    intro he
    apply hgood
    exact Set.mem_iUnion.2 ⟨T,Set.mem_iUnion.2 ⟨hprefix,he⟩⟩
  δpos := hδ
  spos := hs
  approx := by
    intro t _ ht
    exact (lt_of_not_ge ht).le

/-- The corresponding genuine fixed-list probability is the same
prefix union handled by JointChecks, via actual infinitePi projection. -/
theorem frequencyBad_probability (M : Law) [MeasurableSpace M.A] [MeasurableSingletonClass M.A]
    (N : ℕ) (S : Finset ℕ) (hS : ∀ T∈S, 0<T ∧ T≤N) (δ η : ℝ) (hδ : 0≤δ) (hη : 0<η) :
    (Measure.infinitePi (fun _ : ℕ => (lawPMF M.w M.nonneg M.total).toMeasure)).real (frequencyBad M S δ η)≤
      ∑ T∈S, (4*Real.exp (-(T:ℝ)*δ^2/8))/η := by
  have he : frequencyBad M S δ η = (fun stream (i : Fin N)=>stream i.val) ⁻¹'
      (⋃ T∈S,{ω | ∃ ht : T≤N, η≤(volume.restrict (Set.Icc (0:ℝ) 1)).real
        {t | δ≤‖WeightedSinc.fourier (prefixWeight : Fin T→ℝ) (fun i => M.x (ω (Fin.castLE ht i))) t-M.phi t‖}}) := by
    ext ω
    simp only [frequencyBad,Set.mem_iUnion,Set.mem_ofPred_eq,Set.mem_preimage]
    constructor
    · rintro ⟨T,hT,hbad⟩
      exact ⟨T,hT,(hS T hT).2,hbad⟩
    · rintro ⟨T,hT,ht,hbad⟩
      exact ⟨T,hT,hbad⟩
  rw [he,infinite_prefix_event]
  exact all_prefix_frequency_checks M.w M.x M.nonneg M.total N S hS δ η hδ hη
end
end MultiplicationBudget.RollingFourier
