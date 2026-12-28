module

public import StructureCompetition.Angular.Representatives

/-! Extremal values of a zero-winding lift and a strict half-turn count bound for its amplitude. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

variable {φ : ℝ → ℝ} {f : ℂ → ℂ} {d : ℕ}

def bottom (φ : ℝ → ℝ) := sInf (range φ)
def top (φ : ℝ → ℝ) := sSup (range φ)
def amplitude (φ : ℝ → ℝ) := top φ-bottom φ

theorem periodic_range (hp : Function.Periodic φ π) (a : ℝ) :
    range φ=φ '' Icc a (a+π) := by
  refine Set.Subset.antisymm ?_ (image_subset_range _ _)
  rintro _ ⟨t,rfl⟩
  exact ⟨_,Ico_subset_Icc_self (toIcoMod_mem_Ico pi_pos a t),wrap_preserves pi_pos hp a t⟩

theorem Lift.compact (h : Lift f φ 0) : IsCompact (range φ) := by
  rw [periodic_range h.periodic 0]
  exact isCompact_Icc.image h.continuous

theorem Lift.extremes (h : Lift f φ 0) : bottom φ∈range φ ∧ top φ∈range φ :=
  ⟨h.compact.sInf_mem (range_nonempty _),h.compact.sSup_mem (range_nonempty _)⟩

theorem Lift.bounds (h : Lift f φ 0) (s : ℝ) :
    bottom φ≤φ s ∧ φ s≤top φ :=
  ⟨csInf_le h.compact.bddBelow (Set.mem_range_self _),
    le_csSup h.compact.bddAbove (Set.mem_range_self _)⟩

theorem Lift.range (h : Lift f φ 0) : Set.range φ=Icc (bottom φ) (top φ) := by
  refine Set.Subset.antisymm ?_ ((isPreconnected_range h.continuous).ordConnected.out
    h.extremes.1 h.extremes.2)
  rintro _ ⟨s,rfl⟩
  exact h.bounds _

theorem Lift.even_bound (h : Lift f φ 0) (hf : Planar d f) (hd : 0<d) :
    ∃ m : ℕ, d=2*m ∧ amplitude φ<m*π := by
  obtain ⟨p,q,he,hc⟩ := h.counts hf
  have he' : p=q := by omega
  subst q
  have hm : d=2*p := by have := hc.total;omega
  refine ⟨p,hm,?_⟩
  obtain ⟨⟨s,hs⟩,⟨t,ht⟩⟩ := h.extremes
  let u := toIcoMod pi_pos s t
  have hl := toIcoMod_mem_Ico pi_pos s t
  have hu : φ u=top φ := (wrap_preserves pi_pos h.periodic s t).trans ht
  rw [amplitude,←hu,←hs]
  rcases hl.1.eq_or_lt with he|he
  · change s=u at he
    rw [he,sub_self]
    exact mul_pos (Nat.cast_pos.mpr (by omega)) pi_pos
  exact (hc.strict hd _ _ he hl.2).2

end
end StructureCompetition.Angular
