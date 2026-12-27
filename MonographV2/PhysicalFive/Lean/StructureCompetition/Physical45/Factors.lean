module

public import StructureCompetition.Physical45.UniformShift
public import StructureCompetition.Physical45.ElevenBalls

/-! NIL-PHYSICAL-44. A family of actual seventh products has pairwise separated degree-20 inputs in the original ordinary coordinates. -/
@[expose] public section
namespace StructureCompetition.Physical45
open Polynomial IsolatedGaps Set Transition45 Metric
open scoped Polynomial
noncomputable section

def DistinctInputs (p : ℝ[X]) (m : ℕ) (ε : ℝ) : Prop :=
  ∃ S : Set ℝ[X], S.Finite ∧ S.ncard = m ∧ (∀ g ∈ S, ∃ f, LastProduct p f g) ∧
    ∀ g ∈ S, ∀ h ∈ S, g ≠ h → ε < dist (factor g) (factor h)

namespace Center

variable {y : Center} {χ : Normal → Marks45.Chart}
  {K : Set Normal} {P : Ambient} {r δ B : ℝ} {m : ℕ}

lemma Good.shift_le (h : y.Good P r B) : r*shift P r ∈ closedBall (0 : ℝ) B := by
  have ht := h.cap
  simp only [factors,Prod.norm_def,max_lt_iff] at ht
  rw [mem_closedBall,dist_zero_right]
  exact ht.2.2.2.1.le

theorem actual_separation (y : Center) (B : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (P : Ambient) (r : ℝ), y.Good P r B →
      y.scale P r ≠ 0 → y.Realized χ K m δ P r →
      DistinctInputs (y.raw P r) m ε := by
  obtain ⟨C,hC,bound⟩ := y.uniform_shift B
  refine ⟨δ/C,div_pos hδ hC,?_⟩
  intro P r good ne ok
  let g := fun x => y.lowerActual P r (χ x)
  have sep : ∀ x ∈ y.actualRoots χ K P r, ∀ z ∈ y.actualRoots χ K P r,
      x ≠ z → δ/C < dist (factor (g x)) (factor (g z)) := by
    intro x hx z hz hn
    apply (div_lt_iff₀' hC).mpr
    apply lt_of_lt_of_le _ (bound _ good.shift_le _ _
      (y.lower_head (y.scale P r) (χ x)).cap (y.lower_head (y.scale P r) (χ z)).cap)
    rw [←y.observed,←y.observed]
    have a := ok.atlas
    unfold counted at a
    exact a.separated x hx z hz hn
  have inj : InjOn g (y.actualRoots χ K P r) := by
    intro x hx z hz eq
    by_contra h
    have bad := sep x hx z hz h
    rw [eq,dist_self] at bad
    exact (div_pos hδ hC).not_gt bad
  refine ⟨g '' y.actualRoots χ K P r,ok.finite.image _,inj.ncard_image.trans ok.count,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact y.last_product good.leading ne (ok.inside x hx).2 hx.2
  rintro _ ⟨x,hx,rfl⟩ _ ⟨z,hz,rfl⟩ hg
  exact sep x hx z hz (fun eq => hg (congrArg g eq))

end Center

end
end StructureCompetition.Physical45
