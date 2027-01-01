module

public import LogRank.EquinoxAffordable
public import LogRank.WillowLeading

/-! Upper bounds from nuclear norms or minors. High cost forces an actual large square minor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Equinox

open Finset Real
open scoped Classical
open Matrix Angle Compression LogRankConjecture Volume Subtable
variable {X Y H Z J : Type} {f : X → Y → Bool}
  {U V : Finset X} {T W : Finset Y} {L A B c : ℝ} {r n k : ℕ}


open Willow

theorem Cap.of_rank [Fintype Y] (hf : (commMatrix f).rank ≤ r) :
    Cap f (√((r:ℝ)+1)) := by
  intro S T _ _
  exact Tuned.trace ((rank_pullInputs f (Subtype.val : ↥S → X)
    (Subtype.val : ↥T → Y)).trans hf)

theorem by_nuclear (hc : √8 < c) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ r (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
        (commMatrix f).rank ≤ r → ∀ L : ℝ, 0 < L → Cap f L →
          log ((detCommComplexity f:ℝ)+1) ≤ C*√(shift r) + c*profile ((2*L)^2) := by
  obtain ⟨C,hC,H⟩ := Willow.leading hc
  exact ⟨C,hC,fun r X Y _ _ f hf _ hp hh => H r X Y f hf _ (Cap.affordable hp hh)⟩

theorem by_minors (hc : √8 < c) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ r (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
        (commMatrix f).rank ≤ r → ∀ L : ℝ, 0 < L → Minors (Paths.signed f) L →
          log ((detCommComplexity f:ℝ)+1) ≤
            C*√(shift r) + c*profile ((16*L*height (r+1))^2) := by
  obtain ⟨C,hC,H⟩ := by_nuclear hc
  refine ⟨C,hC,?_⟩
  intro r X Y _ _ f hf L hp hh
  have := height_pos (r+1)
  rw [show 16*L*height (r+1) = 2*(8*L*height (r+1)) by ring]
  exact H r X Y f hf _ (by positivity) (cap_of_minors hh hp.le hf)

theorem large_minor (hc : √8 < c) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ r (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
        (commMatrix f).rank ≤ r → ∀ L : ℝ, 0 < L →
          C*√(shift r) + c*profile ((16*L*height (r+1))^2) <
            log ((detCommComplexity f:ℝ)+1) →
          ∃ k : ℕ, 0 < k ∧ k ≤ r+1 ∧
            ∃ (i : Fin k ↪ X) (j : Fin k ↪ Y),
              L^k < |((Paths.signed f).submatrix i j).det| := by
  obtain ⟨C,hC,H⟩ := by_minors hc
  refine ⟨C,hC,?_⟩
  intro r X Y _ _ f hf L hp hh
  by_contra! hm
  apply hh.not_ge (H r X Y f hf L hp ?_)
  intro k hk hr
  exact hm k hk (hr.trans ((Paths.signed_rank f).trans (Nat.add_le_add_right hf 1)))

end LogRank.Equinox
