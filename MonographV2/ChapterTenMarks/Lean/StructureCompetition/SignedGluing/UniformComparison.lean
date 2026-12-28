module

public import StructureCompetition.SignedGluing.LargeLoss

/-!
# Uniform signed gluing for all finite families

SIGNED-GLUING.md (3). The compact set contains individual test
points, so its comparison constant precedes the family size. Either
all centered standard prefixes or the nondegenerate ones may be used.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

theorem signed_gluing {S : Set TrialSpace} (hs : IsCompact S)
    (hd : ∀ x ∈ S, domain x) :
    ∃ C > (0:ℝ), ∀ {ι : Type*} [Fintype ι] [Nonempty ι] (P : Prefix) (x : ι → TrialSpace),
      (∀ i, x i ∈ S) → (∀ i, TestPoint P (x i)) →
      ∀ R : Prefix → Prop, (∀ Q : Prefix, Q.h ≠ 0 → R Q) →
        epsilon x ≤ commonCost R x ∧
        commonCost R x ≤ C * rate (residue P) (epsilon x) := by
  obtain ⟨K,δ,h⟩ := small_rule hs hd
  obtain ⟨M,hM,htr⟩ := uniform_trivial hs
  refine ⟨max K (M/δ*K),lt_max_of_lt_left (zero_lt_one.trans_le h.one),?_⟩
  intro ι _ hi P x hS hp R hR
  refine ⟨epsilon_le_common hR x,?_⟩
  have hr := rate_nonneg (residue P) (epsilon_nonneg x)
  rcases lt_or_ge (epsilon x) δ with he|he
  · exact (h.common hS hp he hR).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hr)
  obtain ⟨i⟩ := hi
  have h₁ := common_trivial (x:=x) hR hM (fun j => htr _ (hS j))
  have h₂ := large_rate h.one (h.eta _ (hS i) P (hp i)) h.positive h.short he hM
  exact h₁.trans (h₂.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hr))

theorem common_zero {ι : Type*} [Fintype ι] [Nonempty ι] {P : Prefix}
    {x : ι → TrialSpace} (hp : ∀ i, TestPoint P (x i))
    {R : Prefix → Prop} (hR : ∀ Q : Prefix, Q.h ≠ 0 → R Q) :
    commonCost R x = 0 ↔ epsilon x = 0 := by
  have hs := (Set.finite_range x).isCompact
  have hd : ∀ z ∈ Set.range x, domain z := by
    rintro _ ⟨i,rfl⟩
    exact ⟨P,hp i⟩
  obtain ⟨C,_,hc⟩ := signed_gluing hs hd
  obtain ⟨hl,hu⟩ := hc P x (fun i => Set.mem_range_self i) hp R hR
  constructor
  · intro h
    exact le_antisymm (hl.trans_eq h) (epsilon_nonneg _)
  intro h
  rw [h,rate_zero,mul_zero] at hu
  exact le_antisymm hu Metric.infDist_nonneg

end
end StructureCompetition.SignedGluing
