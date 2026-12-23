module

public import WitnessCodes.Locate

@[expose] public section
namespace MultiplicationBudget.WitnessCodes
open WitnessRows WitnessSampling Finset Module
noncomputable section

open MeasureTheory
open scoped Pointwise

variable {ι : Type} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {G : Set Ω} {Y : Ω → ι → ℤ} {p : ℝ} {L : ℝ} {h r n : ℕ}

def prescribes (x : ι → ℤ) (g : Fin r × Bool → ι)
    (F : Finset (Fin r)) (U V : Fin r → Finset (Fin r)) :=
  ∀ i ∉ F, diff x g i = (∑ j ∈ U i, diff x g j)-(∑ j ∈ V i, diff x g j)

def PatternBound (μ : Measure Ω) (G : Set Ω) (Y : Ω → ι → ℤ) (h r : ℕ) (p L : ℝ) :=
  ∀ (g : Fin r × Bool → ι), Function.Injective g →
    ∀ F : Finset (Fin r), F.card ≤ h → ∀ U V : Fin r → Finset (Fin r),
      (∀ i, U i ⊆ F ∧ V i ⊆ F ∧ Disjoint (U i) (V i)) →
      μ.real {ω | ω ∈ G ∧ prescribes (Y ω) g F U V} ≤ p^(r-F.card)*L

lemma forced_pattern (q : Fin r → Edge h) :
    ∃ F : Finset (Fin r), F.card ≤ h ∧ ∃ U V : Fin r → Finset (Fin r),
      (∀ i, U i ⊆ F ∧ V i ⊆ F ∧ Disjoint (U i) (V i)) ∧
      ∀ (x : ι → ℤ) (g : Fin r × Bool → ι), fits x g q → prescribes x g F U V := by
  obtain ⟨F,small,paths⟩ := forest q
  have expr (i : Fin r) : ∃ U V : Finset (Fin r),
      (U ⊆ F ∧ V ⊆ F ∧ Disjoint U V) ∧
      ∀ z, value q z i = (∑ j ∈ U, value q z j)-(∑ j ∈ V, value q z j) := by
    obtain ⟨U,hU,V,hV,dis,eq⟩ := paths i
    exact ⟨U,V,⟨hU,hV,dis⟩,eq⟩
  choose U V h using expr
  refine ⟨F,small,U,V,fun i => (h i).1,?_⟩
  rintro x g ⟨_,z,eq⟩ i _
  simp_rw [eq]
  exact (h i).2 z

lemma one_pattern [IsFiniteMeasure μ]
    (bound : PatternBound μ G Y h r p L) (lo : 0 ≤ p) (hi : p ≤ 1) (pos : 0 ≤ L)
    (q : Fin r → Edge h) (g : Fin r × Bool → ι) :
    μ.real {ω | ω ∈ G ∧ fits (Y ω) g q} ≤ p^(r-h)*L := by
  by_cases inj : Function.Injective g
  · obtain ⟨F,size,U,V,ok,rule⟩ := forced_pattern (ι := ι) q
    have sub : {ω | ω ∈ G ∧ fits (Y ω) g q} ⊆ {ω | ω ∈ G ∧ prescribes (Y ω) g F U V} :=
      fun _ hx => ⟨hx.1,rule _ _ hx.2⟩
    exact (measureReal_mono sub).trans ((bound g inj F size U V ok).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one lo hi (by omega)) pos))
  have empty : {ω | ω ∈ G ∧ fits (Y ω) g q} = ∅ :=
    Set.eq_empty_of_forall_notMem (fun _ h => inj h.2.1)
  rw [empty,measureReal_empty]
  positivity

end
end MultiplicationBudget.WitnessCodes
