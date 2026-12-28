module

public import LogRank.LiftTransport
public import LogRank.LiftCompact

/-! Equality of the readings for all true probes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression Filter Topology
variable {I : Type} {b t : ℕ} {τ ρ ε a L R : ℝ}

variable [Fintype I] [DecidableEq I]

theorem lifted_read (hd : 1 ≤ d) (hρ : ρ ≠ 0)
    (P : Key (Key I b) d → ℝ) (Q : Key I b → ℝ)
    (he : ∀ x : Fin t → I → ℝ, Jet.eval (∑ i, ρ • liftPoint b (x i)) ⬝ᵥ P =
      Jet.eval (∑ i, x i) ⬝ᵥ Q)
    (H : Op (Key I b) d)
    (hh : ∀ i, H.col i ∈ positive (lifted I b ρ τ) ∅) :
    Square.read H P t = Square.read (lowered hd ρ H) Q t := by
  funext y
  have hslot (i : Fin t) : H.col (y i) ∈
      Submodule.span ℝ (Set.range fun z => Jet.eval (lifted I b ρ τ z)) := by
    have h := ((mem_positive _ _).mp (hh (y i))).1
    simpa only [Jet.space,lifted_zero,sub_zero] using h
  have hsum (u : Fin t → Finset I) :
      Jet.eval (0 + ∑ i, lifted I b ρ τ (u i)) ⬝ᵥ P =
        Jet.eval (0 + ∑ i, nodes I τ (u i)) ⬝ᵥ Q := by
    rw [zero_add,zero_add]
    exact he (fun i => nodes I τ (u i))
  have h := transport_sum (lifted I b ρ τ) (nodes I τ) (lowerMoments hd ρ)
    (fun z => lower_eval hd hρ (nodes I τ z)) P Q 0 0 hsum (fun i => H.col (y i)) hslot
  rw [eval_zero,eval_zero,one_mix,one_mix,dotProduct_comm _ P,dotProduct_comm _ Q] at h
  exact h

end LogRank.NilTest
