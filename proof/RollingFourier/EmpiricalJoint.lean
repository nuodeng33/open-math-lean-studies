module
public import RollingFourier.OccupancyJoint
public import RollingFourier.PairJoint
public import RollingFourier.PairIdentity

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open MeasureTheory Finset OriginalOuter WeightedSinc
open scoped NNReal
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B] [MeasurableSpace A] [MeasurableSingletonClass A]

def multiplicityBad (x : A → ℤ) (N b : ℕ) : Set (Fin N → A) :=
  {ω | ∃ S : Finset (Fin N), S.card=b+1 ∧ ∃ z : ℤ, ∀ i ∈ S, x (ω i)=z}

theorem common_empirical_failure_bound (w : A → ℝ) (x : A → ℤ)
    (hw : ∀ a, 0 ≤ w a) (hm : ∑ a, w a = 1)
    (cap : ℝ) (hcap0 : 0 ≤ cap) (hcap : ∀ z, OriginalOuter.atom w x z ≤ cap)
    (N b₀ bmax b : ℕ) (S : Finset ℕ) (hS : ∀ T ∈ S, 0 < T ∧ T ≤ N)
    (V : Finset ℤ) (δ η : ℝ) (hδ : 0 ≤ δ) (hη : 0 < η)
    (Δ : ℕ → ℝ) (hΔ : ∀ T ∈ S, 0 ≤ Δ T) :
    let Eocc : Set (Fin N → A) := ⋃ c ∈ Icc b₀ bmax, {ω | ∃ J : Finset (Fin N),
      J.card=16*c ∧ (J.image (fun i => x (ω i))).card ≤ c}
    let Efreq : Set (Fin N → A) := ⋃ T ∈ S, {ω | ∃ ht : T ≤ N,
      η ≤ (volume.restrict (Set.Icc (0:ℝ) 1)).real
        {t | δ ≤ ‖WeightedSinc.fourier (prefixWeight : Fin T → ℝ)
          (fun i => x (ω (Fin.castLE ht i))) t - WeightedSinc.fourier w x t‖}}
    let Epair : Set (ℕ → A) := ⋃ T ∈ S, ⋃ z ∈ V, {ω | (∑ i ∈ range T, (i:ℝ)*cap)+Δ T ≤
      ∑ i ∈ range T, (noExcess (fun i ω => ω i) x i (b:ℝ)).indicator
        (fun ω => ∑ j ∈ range i, if x (ω j)+x (ω i)=z then (1:ℝ) else 0) ω}
    (Measure.infinitePi (fun _ : ℕ => (lawPMF w hw hm).toMeasure)).real
      (((fun ω (i : Fin N) => ω i.val) ⁻¹' (Eocc ∪ multiplicityBad x N b ∪ Efreq)) ∪ Epair) ≤
      (∑ c ∈ Icc b₀ bmax, (N.choose (16*c):ℝ)*((16*c).choose c:ℝ)*((c:ℝ)*cap)^(15*c)) +
      (N.choose (b+1):ℝ)*cap^b +
      (∑ T ∈ S, (4*Real.exp (-(T:ℝ)*δ^2/8))/η) +
      (∑ T ∈ S, (V.card:ℝ)*Real.exp (-(Δ T)^2/(2*(T:ℝ)*(b:ℝ)^2))) := by
  dsimp only
  apply (measureReal_union_le _ _).trans
  apply add_le_add
  · rw [infinite_prefix_event]
    apply (measureReal_union_le _ _).trans
    apply add_le_add
    · apply (measureReal_union_le _ _).trans
      exact add_le_add (all_occupancy_checks w x hw hm cap hcap0 hcap N b₀ bmax)
        (multiplicity_union w x hw hm cap hcap0 hcap N b)
    · exact all_prefix_frequency_checks w x hw hm N S hS δ η hδ hη
  · have H := all_prefix_pair_checks w x hw hm cap hcap0 hcap (b:ℝ≥0) S V Δ hΔ
    simpa using H

theorem common_merge_failure_bound (w : A → ℝ) (x : A → ℤ)
    (v : B → ℝ) (y : B → ℤ) (b D δ : ℝ)
    (hw : ∀ a, 0 ≤ w a) (hm : ∑ a, w a = 1)
    (hv : ∀ a, 0 ≤ v a) (hvm : ∑ a, v a = 1)
    (hcap : ∀ z, OriginalOuter.atom w x z ≤ b)
    (hOld : ∀ z, OriginalOuter.atom v y z ≤ D)
    (hD : 0 < D) (hδ : 0 ≤ δ)
    (N : ℕ) (S : Finset ℕ) (hS : ∀ T ∈ S, 0 < T ∧ T ≤ N) (V : Finset ℤ) :
    (Measure.infinitePi (fun _ : ℕ => (lawPMF w hw hm).toMeasure)).real
      ((fun ω (i : Fin N) => ω i.val) ⁻¹'
        (⋃ T ∈ S, {ω | ∃ h : T ≤ N, ∃ z ∈ V,
          b+δ ≤ (∑ i : Fin T, atom v y (z-x (ω (Fin.castLE h i))))/(T:ℝ)})) ≤
      ∑ T ∈ S, (V.card:ℝ)*Real.exp (-(T:ℝ)*δ^2/(2*D^2)) := by
  rw [infinite_prefix_event]
  exact all_prefix_merge_checks w x v y b D δ hw hm hv hvm hcap hOld hD hδ N S hS V

end
end MultiplicationBudget.RollingFourier
