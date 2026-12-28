import DynamicEnd

open Polynomial TraceCost
open Matrix (trace)
open scoped Classical
noncomputable section
namespace BoundaryGram

open LogRank LogRank.Jet LogRank.Compression Matrix Finset LetterCost

variable {X Z : Type} [Fintype X] [Fintype Z] {k d n : ℕ} {a b C : ℝ}

open LogRank.NilTest LogRank.Square LogRank.Grade

open ScalarDecision

/-- The family receives d, R and a bound on the number of nonzero values.
At fixed d and R only s remains to be chosen. -/
abbrev Policy := ℕ → ℝ → Tree

def ExactScores (D : Policy) (d : ℕ) : Prop :=
  ∀ (s : ℕ) (R : ℝ), 1 ≤ R → Solves (D s R) s (d+d) R

def TreePasses (D : Policy) (T : Finset ℕ) (k d : ℕ) (C : ℝ) : Prop :=
  ∀ {X Z : Type} [Fintype X] [Fintype Z] (z : X → Z → ℝ) (x : X) (f : X → Unit → Bool)
    (p : Key Z d → ℝ) (a L R ε : ℝ),
    0 < a → a ≤ ε → ε ≤ 1 → 2*(k:ℝ) ≤ L → (2*(k:ℝ)/L)^k ≤ ε → 1 ≤ R →
    ((d+d:ℕ):ℝ)+1 ≤ ε^2 * (R^(2*k+1))^2 →
    DegreeLE p k → p (empty Z d) = 0 → en p ≤ 1 →
    let u := damp Z d L *ᵥ p
    let q := quad (-a) u
    (∀ i, Jet.eval (z i - z x) ⬝ᵥ u =
      (a/2) * (Paths.signed f i () - Paths.signed f x ())) →
    (∀ i, Jet.eval (z i - z x) ⬝ᵥ q = 0) →
    (∀ t ∈ T, ∀ H : Op Z d, Moment.Contractive H →
      (∀ i, H.col i ∈ pos (fun _ => 1) d z x) →
      en (Square.read H q t) ≤ ε^2*(1+Angle.mass H)) →
    ∀ s, (entries (fun i => z i - z x)).card ≤ s → ∀ c : X → ℝ,
      (∑ i, c i * ((a/2) * (Paths.signed f i () - Paths.signed f x ())))^4 ≤
        (C*ε) * ((D s R).reply (moment (fun i => z i - z x) c 0))^2

theorem covers_tree {D : Policy} (hD : ExactScores D d) {T : Finset ℕ} (hC : 0 ≤ C) :
    TreePasses D T k d C ↔ CoversFits T k d C := by
  rw [← equivalent hC]
  unfold Passes TreePasses
  constructor
  · intro h X Z hX hZ z x f p a L R ε ha hε h1 hk hL hR hdim hdeg hp hen u q hf hq hT c
    let b := (entries (fun i => z i - z x)).card
    have hh := h z x f p a L R ε ha hε h1 hk hL hR hdim hdeg hp hen hf hq hT b le_rfl c
    rw [hD b R hR _ _ ⟨x,sub_self _⟩ le_rfl] at hh
    exact hh
  intro h X Z hX hZ z x f p a L R ε ha hε h1 hk hL hR hdim hdeg hp hen u q hf hq hT s hs c
  rw [hD s R hR _ _ ⟨x,sub_self _⟩ hs]
  exact h z x f p a L R ε ha hε h1 hk hL hR hdim hdeg hp hen hf hq hT c

/-- The scalar cost is minimized over all exact decoders on the indicated
input class. This is not a lower bound on protocols for the original problem. -/
theorem optimal_policy (d : ℕ) :
    ∃ D : Policy, ExactScores D d ∧
      (∀ s R, 1 ≤ R → Costs (D s R) s (2*min d s)) ∧
      (∀ T k C, 0 ≤ C → (TreePasses D T k d C ↔ CoversFits T k d C)) ∧
      ∀ (s : ℕ) (R : ℝ), 1 ≤ R →
        ∃ z : Rows s, ∃ c : Coeff s, (∃ a, z a = 0) ∧ (entries z).card ≤ s ∧
          ∀ E : Policy, ExactScores E d → 2*min d s ≤ (E s R).steps (moment z c 0) := by
  have h (s : ℕ) (R : ℝ) : ∃ p : Tree, 1 ≤ R →
      Solves p s (d+d) R ∧ Costs p s (2*min d s) := by
    by_cases hr : 1 ≤ R
    · obtain ⟨p,hp⟩ := (at_refit_length s d hr).1
      exact ⟨p,fun _ => hp⟩
    exact ⟨.finish 0,fun h => (hr h).elim⟩
  choose D hD using h
  have he : ExactScores D d := fun s R hr => (hD s R hr).1
  refine ⟨D,he,fun s R hr => (hD s R hr).2,fun _ _ _ hc => covers_tree he hc,?_⟩
  intro s R hR
  obtain ⟨z,c,ha,hz,hh⟩ := unavoidable s (show R ≠ 0 by linarith)
  refine ⟨z,c,ha,hz.le,fun E hE => ?_⟩
  rw [show 2 * min d s = min (d+d) (2*s) by omega]
  exact (hh (d+d) _ (fun y w h₁ h₂ => hE _ _ hR y w h₁ h₂.le)).2

end BoundaryGram
end
