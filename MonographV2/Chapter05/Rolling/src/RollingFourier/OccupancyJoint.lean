module
public import RollingFourier.InfinitePrefix
public import RollingFourier.OccupancyToMass

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open MeasureTheory Finset
noncomputable section
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- All cardinality scales in the small-set check are imposed on one
pre-supplied iid list, before any future retention choice. The exact
finite sum uses the original binomial factor for 16b inspected
positions and b independent representatives. -/
theorem all_occupancy_checks (w : A → ℝ) (x : A → ℤ)
    (hw : ∀ a, 0 ≤ w a) (hm : ∑ a, w a = 1)
    (cap : ℝ) (hcap0 : 0 ≤ cap) (hcap : ∀ z, OriginalOuter.atom w x z ≤ cap)
    (N b₀ bmax : ℕ) :
    (Measure.pi (fun _ : Fin N => (lawPMF w hw hm).toMeasure)).real
      (⋃ b ∈ Icc b₀ bmax, {ω | ∃ S : Finset (Fin N),
        S.card = 16*b ∧ (S.image (fun i => x (ω i))).card ≤ b}) ≤
      ∑ b ∈ Icc b₀ bmax,
        (N.choose (16*b):ℝ)*((16*b).choose b:ℝ)*((b:ℝ)*cap)^(15*b) := by
  apply (measureReal_biUnion_finset_le _ _).trans
  apply sum_le_sum
  intro b _
  have h : b+15*b = 16*b := by omega
  simpa [h] using small_set_occupancy w x hw hm cap hcap0 hcap N b (15*b)

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
/-- On success of the common-list small-set check, every retained
sublist simultaneously satisfies the exact empirical mass upper bound.
There is no conditioning or independence assumption on the accepted
sublist, which can be selected adaptively using prior gate histories. -/
theorem successful_occupancy_all_retained (x : A → ℤ) (N b₀ bmax : ℕ)
    (hbmax : b₀ ≤ bmax) (ω : Fin N → A)
    (hgood : ω ∉ (⋃ b ∈ Icc b₀ bmax, {ω | ∃ S : Finset (Fin N),
        S.card = 16*b ∧ (S.image (fun i => x (ω i))).card ≤ b})) :
    ∀ S : Finset (Fin N), 0 < S.card → ∀ U : Finset ℤ, U.card ≤ bmax →
      setMass (retainedWeight S) (fun i => x (ω i)) U ≤ 16*((U.card:ℝ)+b₀)/S.card := by
  intro S hS
  apply all_small_sets_retained S hS (fun i => x (ω i)) b₀ bmax hbmax
  intro b hb₀ hbmax' h
  exact hgood (Set.mem_iUnion.2 ⟨b,Set.mem_iUnion.2 ⟨mem_Icc.2 ⟨hb₀,hbmax'⟩,h⟩⟩)

end
end MultiplicationBudget.RollingFourier
