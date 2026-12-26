module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Tactic.Linarith

/-! The periodic cut-and-reflect argument behind ANGULAR §3: any interval
without an interior turn is contained in one of the two longest output arcs.
No sextic sampling, finite parameter enumeration or inverse-function claim. -/
@[expose] public section
namespace StructureCompetition.Angular.AlternatingBands
open Real Set Filter Topology

/-- Passing a reflected-turn barrier is impossible for a branch not having
an interior local extremum. Hypotheses are the exact slope and reflection
facts furnished by the sextic lift. -/
theorem low_or_high {φ : ℝ → ℝ} {b s t : ℝ}
    (hb₀ : 0 < b) (hb : b < π/2)
    (hper : Function.Periodic φ π)
    (href : ∀ x, φ (x+π/2)=2*π-φ x)
    (hfirst : ∀ x∈Icc 0 b, φ x ≤ 2*π-φ b)
    (hasc : StrictMonoOn φ (Icc b (π/2)))
    (hmin : IsLocalMin φ b)
    (hs : 0 ≤ s) (_hst : s < t) (ht : t ≤ 2*π)
    (hno : ∀ x∈Ioo s t, ¬IsLocalExtr φ x) :
    (∀ x∈Icc s t, φ x ≤ 2*π-φ b) ∨
    (∀ x∈Icc s t, φ b ≤ φ x) := by
  have upper (x) (hx : x∈Icc b (b+π/2)) : φ b ≤ φ x := by
    rcases le_or_gt x (π/2) with hh|hh
    · exact hasc.monotoneOn ⟨le_rfl,hb.le⟩ ⟨hx.1,hh⟩ hx.1
    obtain he := href (x-π/2)
    rw [sub_add_cancel] at he
    have hv := hfirst (x-π/2) ⟨by linarith,by linarith [hx.2]⟩
    linarith
  have lower (x) (hx : x∈Icc (b+π/2) (b+π)) : φ x ≤ 2*π-φ b := by
    obtain he := href (x-π/2)
    rw [sub_add_cancel] at he
    have hv := upper (x-π/2) ⟨by linarith [hx.1],by linarith [hx.2]⟩
    linarith
  have liftMax (a : ℝ) (hm : IsLocalMin φ a) : IsLocalMax φ (a+π/2) := by
    have hf : Continuous (fun x : ℝ => x-π/2) := continuous_id.sub continuous_const
    have hh : Tendsto (fun x : ℝ => x-π/2) (𝓝 (a+π/2)) (𝓝 a) := by
      simpa using hf.tendsto (a+π/2)
    filter_upwards [hh.eventually hm] with x hx
    have he := href (x-π/2)
    rw [sub_add_cancel] at he
    rw [href]
    linarith
  have shiftMin : IsLocalMin φ (b+π) := by
    have hf : Continuous (fun x : ℝ => x-π) := continuous_id.sub continuous_const
    have hh : Tendsto (fun x : ℝ => x-π) (𝓝 (b+π)) (𝓝 b) := by
      simpa using hf.tendsto (b+π)
    filter_upwards [hh.eventually hmin] with x hx
    rw [hper]
    simpa only [hper.sub_eq] using hx
  have cut {u : ℝ} (h : s<u) (he : IsLocalExtr φ u) : t≤u :=
    le_of_not_gt fun htu => hno u ⟨h,htu⟩ he
  by_cases h₁ : s < b
  · left
    have ht₁ := cut h₁ (Or.inl hmin)
    exact fun x hx => hfirst x ⟨hs.trans hx.1,hx.2.trans ht₁⟩
  by_cases h₂ : s < b+π/2
  · right
    have ht₂ := cut h₂ (Or.inr (liftMax b hmin))
    exact fun x hx => upper x ⟨(le_of_not_gt h₁).trans hx.1,hx.2.trans ht₂⟩
  by_cases h₃ : s < b+π
  · left
    have ht₃ := cut h₃ (Or.inl shiftMin)
    exact fun x hx => lower x ⟨(le_of_not_gt h₂).trans hx.1,hx.2.trans ht₃⟩
  by_cases h₄ : s < b+π+π/2
  · right
    have ht₄ := cut h₄ (Or.inr (liftMax (b+π) shiftMin))
    intro x hx
    have hv := upper (x-π) ⟨by linarith [hx.1],by linarith [hx.2]⟩
    simpa only [hper.sub_eq] using hv
  left
  intro x hx
  have hv := lower (x-π) ⟨by linarith [hx.1],by linarith [hx.2]⟩
  simpa only [hper.sub_eq] using hv

#print axioms low_or_high
end StructureCompetition.Angular.AlternatingBands
