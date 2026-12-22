module

public import StructureCompetition.TranslatedMatrices.AlmostEverywhere

/-! The support theorem for finite positive measures and integrable error constants. -/
@[expose] public section
namespace StructureCompetition.TranslatedMatrices
open Matrix Module Set Topology Filter MeasureTheory
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : Ω → Mat n} {κ : ℝ}

lemma consequences {B H : Mat n} (hs : B.IsSymm) (hp : 0 < κ)
    (hv : 2*(H.rank:ℝ) < κ → Vanishes (support H) B)
    (ha : 4*(H.rank:ℝ)-2 < κ → B.PosSemidef) : Conclusions B H κ := by
  have hr (hk : 2*(H.rank:ℝ) < κ) : B.rank ≤ 2*H.rank := by
    simpa only [support_rank] using (hv hk).rank_bound
  refine ⟨?_,fun hk => ⟨hv hk,hr hk⟩,?_⟩
  · intro hz
    have hh := hr (by simpa [hz] using hp)
    rw [hz,mul_zero] at hh
    exact zero_rank (Nat.eq_zero_of_le_zero hh)
  intro hk
  have ht : 2*(H.rank:ℝ) < κ := by
    by_cases hz : H.rank = 0
    · simpa [hz] using hp
    have h1 : 1 ≤ (H.rank:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
    linarith
  exact ⟨ha hk,(hv ht).support hs (ha hk)⟩

theorem integral_mixture [IsFiniteMeasure μ] (hp : 0 < κ) (h : Entries μ A)
    (hs : ∀ᵐ w ∂μ, (A w).IsSymm) (hb : Uniform μ A κ) :
    ∀ᵐ w ∂μ, Conclusions (A w) (aggregate μ A) κ := by
  let H := aggregate μ A
  have he := partial_conclusions hp h hs hb
  have hv : ∀ᵐ w ∂μ, 2*(H.rank:ℝ) < κ → Vanishes (support H) (A w) := by
    by_cases hk : 2*(H.rank:ℝ) < κ
    · exact (ae_vanishes (W := support H) h (fun S hS => ((he S hS).2.1 hk).1)).mono
        fun _ hw _ => hw
    exact Eventually.of_forall fun _ hh => (hk hh).elim
  have ha : ∀ᵐ w ∂μ, 4*(H.rank:ℝ)-2 < κ → (A w).PosSemidef := by
    by_cases hk : 4*(H.rank:ℝ)-2 < κ
    · exact (ae_psd h hs (fun S hS => ((he S hS).2.2 hk).1)).mono fun _ hw _ => hw
    exact Eventually.of_forall fun _ hh => (hk hh).elim
  filter_upwards [hs,hv,ha] with w hw hv' ha'
  exact consequences hw hp hv' ha'

theorem integral_rank_one [IsFiniteMeasure μ] (hk : 2 < κ) (h : Entries μ A)
    (hs : ∀ᵐ w ∂μ, (A w).IsSymm) (hb : Uniform μ A κ) (hr : (aggregate μ A).rank = 1) :
    ∃ v : Vec n, v ≠ 0 ∧ ∀ᵐ w ∂μ, ∃ c ≥ (0:ℝ), A w = c • vecMulVec v v := by
  let W := support (aggregate μ A)
  have hw : finrank ℝ W = 1 := (support_rank _).trans hr
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (pivots W).card by rw [pivot_card,hw]; decide)
  let a : Index W := ⟨j,hj⟩
  refine ⟨column a,?_,?_⟩
  · intro he
    have hh := (column_leads a).1
    simp [he] at hh
  filter_upwards [hs,integral_mixture (by linarith : 0 < κ) h hs hb] with w hw' he
  obtain ⟨hp,hB⟩ := he.2.2 (by rw [hr]; norm_num; linarith)
  exact rank_one_factor hw a hw' hp hB

end

end StructureCompetition.TranslatedMatrices
