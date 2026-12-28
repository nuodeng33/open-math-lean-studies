module

public import StructureCompetition.PencilSelection.Grid

/-!
# Two functions agreeing with a single chart near infinity

PENCIL-SELECTION.md §3. The proof applies to any local property
of a rule that depends only on the germ. Equality with the fallback
on both tails is crucial for the projective gluing.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open scoped ContDiff


variable {Y : Type*}

/-- Use the chart of the unique matching grid interval if present. -/
def alternate (δ : ℝ) (f : ℤ → ℝ → Y) (g : ℝ → Y) (i : Bool) (t : ℝ) : Y := by
  classical
  exact if h : ∃ k, parity k = i ∧ NearIndex δ t k then f h.choose t else g t

theorem alternate_eq {δ t : ℝ} {k : ℤ} (h : NearIndex δ t k)
    (f : ℤ → ℝ → Y) (g : ℝ → Y) :
    alternate δ f g (parity k) t = f k t := by
  classical
  have he : ∃ j, parity j = parity k ∧ NearIndex δ t j := ⟨k,rfl,h⟩
  rw [alternate,dite_eq_left he,near_unique he.choose_spec.1 he.choose_spec.2 h]

theorem alternate_far {B δ t : ℝ} (f : ℤ → ℝ → Y) (g : ℝ → Y)
    (hf : ∀ k : ℤ, B < |(k:ℝ)*δ| → f k = g)
    (ht : B+δ < |t|) (i : Bool) : alternate δ f g i t = g t := by
  classical
  unfold alternate
  split
  · rename_i h
    have hk : |t-(h.choose:ℝ)*δ| < δ := h.choose_spec.2
    have hv := (abs_sub_abs_le_abs_sub t ((h.choose:ℝ)*δ)).trans_lt hk
    rw [hf h.choose (by linarith)]
  rfl

theorem alternating_rules {p : (ℝ → Y) → ℝ → Prop}
    (hl : ∀ t, ∃ f : ℝ → Y, ∀ᶠ s in 𝓝 t, p f s)
    (hc : ∀ f g t, f =ᶠ[𝓝 t] g → p g t → p f t)
    {g : ℝ → Y} {B : ℝ}
    (hg : ∀ t, B < |t| → p g t) :
    ∃ f : Bool → ℝ → Y, (∀ t, ∃ i, p (f i) t) ∧
      ∀ t, B+2 < |t| → ∀ i, f i t = g t := by
  obtain ⟨δ,hδ,hd,hu⟩ := uniform_intervals hl (B+1)
  have hex (k : ℤ) : ∃ f, (∀ t, NearIndex δ t k → p f t) ∧
      (B+1 < |(k:ℝ)*δ| → f = g) := by
    rcases le_or_gt |(k:ℝ)*δ| (B+1) with h|h
    · obtain ⟨f,hf⟩ := hu _ h
      exact ⟨f,hf,fun he => (h.not_gt he).elim⟩
    refine ⟨g,?_,fun _ => rfl⟩
    intro t ht
    apply hg
    have hv := abs_sub_abs_le_abs_sub ((k:ℝ)*δ) t
    rw [abs_sub_comm _ t] at hv
    unfold NearIndex at ht
    linarith
  choose f hf he using hex
  refine ⟨alternate δ f g,?_,fun t ht => alternate_far f g he (by linarith)⟩
  intro t
  have hk := near_floor hδ t
  refine ⟨parity ⌊t/δ⌋,hc _ _ _ ?_ (hf _ _ hk)⟩
  filter_upwards [near_open hk] with s hs
  exact alternate_eq hs f g

end
end StructureCompetition.PencilSelection
