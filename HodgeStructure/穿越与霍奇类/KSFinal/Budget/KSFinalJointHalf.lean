import KSFinalJointDivisor

namespace KSFinal
noncomputable section
namespace Budget
open KSFull KSFinal.Actual KSFinal.Quartic Filter Topology

variable {d : ℚ}


open KSFinal.Forms KSClifford KSClifford.System
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)
variable {I : Type} {K : I → IntermediateField ℚ ℝ}

namespace FamilyData
variable (F : FamilyData K d)

open Background

theorem six_blind (hd : d≠0) (h : F.six) :
    F.maps ≤ blind ℚ Actual.factor (witness hd) := by
  obtain ⟨ht,he,hc,_⟩ := pair_data hd
  apply Algebra.adjoin_le
  rintro A (rfl|rfl|⟨z,hz,hA⟩)
  · exact reverse_anti _ _ _ ht he
  · exact trace_blind (witness_unit hd) hc
  obtain ⟨ha,hb⟩ := F.short_pair h hd z hz
  rcases hA with rfl|rfl
  · exact left_mem ℚ _ _ _ ha hb
  · exact right_mem ℚ _ _ _ ha hb

theorem six_identity (hd : d≠0) (h : F.six) :
    ∀ A ∈ F.maps, A (Actual.factor * trial) = Actual.factor * A trial := by
  obtain ⟨_,_,_,ha,hb⟩ := pair_data hd
  exact fun _ hh => (F.six_blind hd h hh trial ha hb).2.2

theorem six_certificate [Nonempty I] (hd : d≠0) (h : F.six) :
    ∀ ω ∈ F.products, certificate ω=0 := by
  intro ω hω
  rw [certificate_val,defect_val,F.six_identity hd h _ (F.shared_read hω),
    sub_self,mul_zero,Matrix.trace_zero,mul_zero]

theorem six_error (hd : d≠0) (h : F.six) (e : ℚ) (he : 0≤e) :
    (∃ A ∈ F.maps, euclidean.within A (wanted d) e) ↔ (2:ℚ)⁻¹ ≤ e := by
  constructor
  · rintro ⟨A,hA,ha⟩
    obtain ⟨c,hc,ht⟩ := factor_similarity
    obtain ⟨h0,h1,_⟩ := uniform_pair ℝ hd
    exact euclidean.lower A (wanted d) (LinearMap.mulLeft ℚ Actual.factor) trial trial_ne
      e c hc ht h0 h1 (F.six_identity hd h A hA) he ha
  intro he'
  obtain ⟨A,hA,ha⟩ := (ordinary_threshold ℝ hd e he).mpr he'
  exact ⟨A,F.basic_le hA,ha⟩

def sharp : Prop := (∀ ω ∈ F.products, certificate ω=0) ∧
    observedQ ∉ F.products ∧ zL ℚ ∉ F.products ∧
    (∀ e : ℚ, 0≤e → ((∃ A ∈ F.maps, euclidean.within A (wanted d) e) ↔ (2:ℚ)⁻¹ ≤ e)) ∧
    (∃ U ∈ F.maps, ∃ V ∈ F.maps, wanted d = U * (read observedQ + V))

theorem sharp_of_six [Nonempty I] (hd : d≠0) (h : F.six) : F.sharp := by
  have hc := F.six_certificate hd h
  refine ⟨hc,?_,?_,F.six_error hd h,F.one_use hd⟩
  · exact fun he => one_ne_zero (certificate_observed.symm.trans (hc _ he))
  · intro he
    have hh := hc _ he
    rw [certificate_raw] at hh
    norm_num at hh

end FamilyData

theorem three_enough [Finite I] [Nonempty I] (K : I → IntermediateField ℚ ℝ)
    (hd : 0<d) (h : enough₃ (Bundle K)) : ∃ F : FamilyData K d, F.sharp := by
  obtain ⟨F,hF⟩ := six_exists K hd h
  exact ⟨F,F.sharp_of_six hd.ne' hF⟩

/-- Three units can already force the target-specific threshold, while
    no family on that budget is complete even on rational endomorphisms. -/
theorem three_not_four [Fintype I] [Nonempty I] (K : I → IntermediateField ℚ ℝ)
    [∀ i, FiniteDimensional ℚ (K i)] (hd : 0<d)
    (h : ∑ i, Module.finrank ℚ (K i) = 3) :
    (∃ F : FamilyData K d, F.sharp) ∧
    (∀ F : FamilyData K d, ¬F.complete ∧ ¬F.all) := by
  have he : Module.finrank ℚ (Bundle K) = ∑ i, Module.finrank ℚ (K i) :=
    Module.finrank_pi_fintype ℚ
  have ha : enough₃ (Bundle K) := by
    intro _
    rw [he,h]
  have hu : ¬∃ F : FamilyData K d, F.complete := by
    rw [(total_degree hd K).2,h]
    decide
  exact ⟨three_enough K hd ha,fun F =>
    ⟨fun hh => hu ⟨F,hh⟩,fun hh => hu ⟨F,F.all_complete hh⟩⟩⟩

end Budget
end
end KSFinal
