import DynamicTree
import DynamicPair
import DynamicRecurrence
open Finset Filter OrderWindow
open scoped Topology Classical
noncomputable section
namespace ScalarDecision

variable {s n : ℕ} {T : Finset ℕ}

open BoundaryGram

variable {R : ℝ}

/-- All anchored real Gram data are admitted, even with a different
number of rows or coordinate dimension from one instance to another. -/
def Solves (p : Tree) (s n : ℕ) (R : ℝ) : Prop :=
  ∀ {X Z : Type} [Fintype X] [Fintype Z] (z : X → Z → ℝ) (c : X → ℝ),
    (∃ a, z a = 0) → (entries z).card ≤ s → p.reply (moment z c 0) = score z c R n

def Costs (p : Tree) (s k : ℕ) : Prop :=
  ∀ {X Z : Type} [Fintype X] [Fintype Z] (z : X → Z → ℝ) (c : X → ℝ),
    (∃ a, z a = 0) → (entries z).card ≤ s → p.steps (moment z c 0) ≤ k

/-- Quantifier order: a single anchor example is chosen before either
the horizon, the algorithm or any resulting sequence of requests. -/
theorem unavoidable (s : ℕ) (hR : R ≠ 0) :
    ∃ z : Rows s, ∃ c : Coeff s, (∃ a, z a = 0) ∧ (entries z).card = s ∧
      ∀ n, ∀ p : Tree, (∀ (y : Rows s) (w : Coeff s), (∃ a, y a = 0) → (entries y).card = s →
        p.reply (moment y w 0) = score y w R n) →
        let T := p.path (moment z c 0)
        (Icc 1 n ⊆ T ∨ 2*s ≤ T.card) ∧ min n (2*s) ≤ p.steps (moment z c 0) := by
  obtain ⟨z,c,ha,hz,hh⟩ := all_pairs s hR
  refine ⟨z,c,ha,hz,fun n p hp => ?_⟩
  let T := p.path (moment z c 0)
  have h : Icc 1 n ⊆ T ∨ 2*s ≤ T.card := by
    by_contra! h
    obtain ⟨y,w,hy,hw,he,hn⟩ := hh n T (path_pos _ _) ⟨h.2,h.1⟩
    apply hn
    rw [← hp _ _ hy hw,← hp _ _ ha hz]
    exact path_reply p _ _ (fun k hk => congrFun he ⟨k,hk⟩)
  refine ⟨h,le_trans ?_ (path_size p _)⟩
  rcases h with h|h
  · have hc := card_le_card h
    rw [Nat.card_Icc] at hc
    change min n (2*s) ≤ T.card
    omega
  exact (min_le_right _ _).trans h

theorem adaptive_minimum (s n : ℕ) (hR : R ≠ 0) :
    IsLeast {k : ℕ | ∃ p : Tree, Solves p s n R ∧ Costs p s k} (min n (2*s)) := by
  constructor
  · obtain ⟨f,hf⟩ := explicit_decoder s n R
    let T := Icc 1 (min n (2*s))
    have hc : T.card = min n (2*s) := by
      unfold T
      rw [Nat.card_Icc]
      omega
    obtain ⟨p,h⟩ := implement T (fun _ hk => (mem_Icc.mp hk).1) f
    refine ⟨p,?_,?_⟩
    · intro X Z _ _ z c ha hz
      exact (h _).1.trans (hf z c ha hz)
    intro X Z _ _ z c _ _
    exact ((h (moment z c 0)).2.trans hc).le
  obtain ⟨z,c,ha,hz,hh⟩ := unavoidable s hR
  rintro k ⟨p,hp,hk⟩
  exact (hh n p (fun y w h₁ h₂ => hp y w h₁ h₂.le)).2.trans (hk z c ha hz.le)

/-- The horizon in the original refit inequality is d+d. -/
theorem at_refit_length (s d : ℕ) (hR : 1 ≤ R) :
    IsLeast {k : ℕ | ∃ p : Tree, Solves p s (d+d) R ∧ Costs p s k} (2*min d s) := by
  rw [show 2*min d s = min (d+d) (2*s) by omega]
  exact adaptive_minimum _ _ (by linarith)

end ScalarDecision
end
