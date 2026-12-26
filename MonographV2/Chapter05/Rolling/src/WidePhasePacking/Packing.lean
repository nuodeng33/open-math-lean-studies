module

public import WidePhasePacking.Turns

@[expose] public section
namespace MultiplicationBudget.WidePhasePacking
open Finset MeasureTheory ActivationGrowth ActivationGeometry
noncomputable section

def group (w : ℕ → ℝ) (buckets : ℕ → Finset ℕ) (theta : ℝ) (U : Finset ℕ) : Set ℝ :=
  {x | ∀ k ∈ U, good w theta (buckets k) x}

/-- Shift the actual nineteen integer cells onto the needed dyadic levels.
Integer cells may be negative, but shifted levels are always nonnegative. -/
def levels (U : Finset ℕ) : Finset ℕ := (wideCover U).image (fun x => (x+10).toNat)

lemma cell_level {U : Finset ℕ} {x : ℤ} (hx : x ∈ wideCover U) :
    ∃ k ∈ U, k+2 ≤ (x+10).toNat ∧ (x+10).toNat ≤ k+20 := by
  obtain ⟨k,hk,h⟩ := mem_wideCover.mp hx
  obtain ⟨hl,hh⟩ := mem_Ico.mp h
  refine ⟨k,hk,?_,?_⟩ <;> omega

lemma levels_card (U : Finset ℕ) : (levels U).card = (wideCover U).card := by
  unfold levels
  apply card_image_of_injOn
  intro x hx y hy he
  change (x+10).toNat = (y+10).toNat at he
  obtain ⟨k,_,h⟩ := mem_wideCover.mp hx
  obtain ⟨l,_,h'⟩ := mem_wideCover.mp hy
  obtain ⟨hl,hh⟩ := mem_Ico.mp h
  obtain ⟨hl',hh'⟩ := mem_Ico.mp h'
  omega

lemma gap {M : ℝ} {w : ℕ → ℝ} {B : ℕ → Finset ℕ} {U : Finset ℕ}
    (hM : 0 < M) (h : FrequencyPacking.Aligned M w B U) (theta : ℝ)
    {j : ℕ} (hj : j ∈ levels U) :
    FrequencyPacking.Excludes (group w B theta U) (1/M) j := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
  obtain ⟨k,hk,hlo,hhi⟩ := cell_level hx
  intro a ha b hb small
  obtain ⟨z,hz,hza,hzb⟩ := common (fun z hz => (h k hk z hz).2.2) (ha k hk) (hb k hk)
  obtain ⟨hl,hh,_⟩ := h k hk z hz
  have hs := small.trans (FrequencyPacking.length_anti (by positivity : 0 ≤ (1/M:ℝ)) hlo)
  have hgap := bucket_gap hM hl hh hza hzb hs
  exact hgap.trans (FrequencyPacking.length_anti (by positivity : 0 ≤ (1/M:ℝ))
    (show (x+10).toNat+1 ≤ k+23 by omega))

/-- This is the original weighted turns-majority measure bound, with the
actual real length of the union of closed J_k intervals. The generic dyadic
packing theorem is reused, but not the old three-cell simultaneous theorem. -/
theorem simultaneous_wide {M : ℝ} {w : ℕ → ℝ} {B : ℕ → Finset ℕ} {U : Finset ℕ}
    (hM : 0 < M) (h : FrequencyPacking.Aligned M w B U) (theta : ℝ) :
    volume.real (FrequencyPacking.band M ∩ group w B theta U) ≤
      (1/M)*(2:ℝ)^(-length U) := by
  have hp : volume.real (FrequencyPacking.band M ∩ group w B theta U) ≤
      (1/M)/(2:ℝ)^(levels U).card := by
    apply FrequencyPacking.packing (a := -(1/(4*M))) (by positivity)
    · intro x hx
      refine ⟨hx.1.1,hx.1.2.trans ?_⟩
      field_simp
      norm_num
    · intro j hj
      exact (gap hM h theta hj).subset Set.inter_subset_right
  rw [levels_card] at hp
  rw [length_eq_card,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast]
  simpa [div_eq_mul_inv] using hp

lemma measurable_near (theta : ℝ) (z : ℕ) : MeasurableSet {x : ℝ | near theta (x*z)} := by
  rw [show {x : ℝ | near theta (x*z)} =
    ⋃ n : ℤ, {x : ℝ | |x*z-theta-(n:ℝ)| ≤ tau} by ext x; simp [near]]
  exact MeasurableSet.iUnion (fun _ => (isClosed_le (by fun_prop) continuous_const).measurableSet)

lemma measurable_good (w : ℕ → ℝ) (theta : ℝ) (B : Finset ℕ) :
    MeasurableSet {x : ℝ | good w theta B x} := by
  classical
  let H := B.powerset.filter fun S => (∑ z ∈ B, w z) < 2*∑ z ∈ S, w z
  rw [show {x : ℝ | good w theta B x} =
    ⋃ S ∈ H, ⋂ z ∈ S, {x : ℝ | near theta (x*z)} by
      ext x
      simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_iInter,H,mem_filter,mem_powerset,good,exists_prop,and_assoc]]
  exact MeasurableSet.iUnion (fun S => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun z => MeasurableSet.iInter fun _ => measurable_near theta z)

lemma measurable_group (w : ℕ → ℝ) (B : ℕ → Finset ℕ) (theta : ℝ) (U : Finset ℕ) :
    MeasurableSet (group w B theta U) := by
  rw [show group w B theta U = ⋂ k ∈ U, {x | good w theta (B k) x} by ext; simp [group]]
  exact MeasurableSet.iInter (fun k => MeasurableSet.iInter fun _ => measurable_good w theta (B k))

end
end MultiplicationBudget.WidePhasePacking
