module

public import StructureCompetition.Angular.SectorComponents

/-! Strict angular monotonicity on every closed span with no local extremum in its interior. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

variable {φ : ℝ → ℝ} {a b t : ℝ}

def Sweeps (φ : ℝ → ℝ) (a b : ℝ) := a<b ∧ ∀ t∈Ioo a b, ¬IsLocalExtr φ t

def MonotonePiece (φ : ℝ → ℝ) (a b : ℝ) :=
  a<b ∧ (StrictMonoOn φ (Icc a b) ∨ StrictAntiOn φ (Icc a b))

theorem Sweeps.between (h : Sweeps φ a b) (hc : Continuous φ) (ht : t∈Ioo a b) :
    min (φ a) (φ b)<φ t ∧ φ t<max (φ a) (φ b) := by
  have hm : (Icc a b).Nonempty := ⟨a,le_rfl,h.1.le⟩
  have hh := Ioo_subset_Icc_self ht
  constructor
  · obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn hm hc.continuousOn
    by_contra! hn
    have hv : φ x=min (φ a) (φ b) → False := by
      intro he
      have hg : IsMinOn φ (Icc a b) t := fun y hy =>
        hn.trans (he.symm.trans_le (hmin hy))
      exact h.2 _ ht (Or.inl (hg.isLocalMin (Icc_mem_nhds ht.1 ht.2)))
    have he := lt_of_le_of_ne ((hmin hh).trans hn) hv
    have hi : x∈Ioo a b := ⟨lt_of_le_of_ne hx.1 (fun eq =>
      (he.trans_le (min_le_left ..)).ne (congrArg φ eq.symm)),lt_of_le_of_ne hx.2 (fun eq =>
      (he.trans_le (min_le_right ..)).ne (congrArg φ eq))⟩
    exact h.2 _ hi (Or.inl (hmin.isLocalMin (Icc_mem_nhds hi.1 hi.2)))
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn hm hc.continuousOn
  by_contra! hn
  have hv : max (φ a) (φ b)=φ x → False := by
    intro he
    have hg : IsMaxOn φ (Icc a b) t := fun y hy =>
      (hmax hy).trans (he.symm.trans_le hn)
    exact h.2 _ ht (Or.inr (hg.isLocalMax (Icc_mem_nhds ht.1 ht.2)))
  have he := lt_of_le_of_ne (hn.trans (hmax hh)) hv
  have hi : x∈Ioo a b := ⟨lt_of_le_of_ne hx.1 (fun eq =>
    ((le_max_left ..).trans_lt he).ne (congrArg φ eq)),lt_of_le_of_ne hx.2 (fun eq =>
    ((le_max_right ..).trans_lt he).ne (congrArg φ eq.symm))⟩
  exact h.2 _ hi (Or.inr (hmax.isLocalMax (Icc_mem_nhds hi.1 hi.2)))

theorem Sweeps.distinct (h : Sweeps φ a b) (hc : Continuous φ) : φ a≠φ b := by
  intro he
  obtain ⟨t,h₁,h₂⟩ := exists_between h.1
  have hv := h.between hc (show t∈Ioo a b from ⟨h₁,h₂⟩)
  rw [he,min_self,max_self] at hv
  exact hv.1.not_ge hv.2.le

theorem Sweeps.injective (h : Sweeps φ a b) (hc : Continuous φ) : InjOn φ (Icc a b) := by
  have ne (x y) (hx : x∈Icc a b) (hy : y∈Icc a b) (hxy : x<y) : φ x≠φ y :=
    Sweeps.distinct ⟨hxy,fun _ ht => h.2 _ ⟨hx.1.trans_lt ht.1,ht.2.trans_le hy.2⟩⟩ hc
  intro x hx y hy eq
  exact le_antisymm (le_of_not_gt (fun hl => ne y x hy hx hl eq.symm))
    (le_of_not_gt (fun hl => ne x y hx hy hl eq))

theorem Sweeps.monotone (h : Sweeps φ a b) (hc : Continuous φ) : MonotonePiece φ a b := by
  refine ⟨h.1,?_⟩
  rcases le_total (φ a) (φ b) with hl|hl
  · exact Or.inl (ContinuousOn.strictMonoOn_of_injOn_Icc h.1.le hl hc.continuousOn (h.injective hc))
  exact Or.inr (ContinuousOn.strictAntiOn_of_injOn_Icc h.1.le hl hc.continuousOn (h.injective hc))

end
end StructureCompetition.Angular
