import OrbitPermutation
import Mathlib.Topology.Instances.ZMod

/-! The group of marked translates in the equal-weight case of odd degree d.
Parameter t gives d = 2t + 5. We work in the orthonormal frequency coordinates.
The geometric identification of the signs is a separate calculation. -/
open StructureCompetition SupportChoice Set Filter Topology Module
open scoped Classical
noncomputable section
namespace OrbitBudget

abbrev degree (t : ℕ) := 2*t+5
abbrev Base (t : ℕ) := ZMod (degree t)
abbrev Free (t : ℕ) := Fin (2*t+3)
abbrev Nodes (t : ℕ) := Free t → Base t
abbrev Modes (t : ℕ) := Class (Base t) (Free t)
abbrev packet (t : ℕ) := Tests (Nodes t)
abbrev signals (t : ℕ) := freq (A := Base t) (J := Free t)
abbrev translate (t : ℕ) := Response (signals t)
abbrev sphere (t : ℕ) := sphereK (Modes t) (packet t)
abbrev count (t : ℕ) := (degree t)^(2*t+3)
abbrev target (t : ℕ) := Real.sqrt (1 - 1 / (Nat.factorial (2*t+4) : ℝ))

def marking (t : ℕ) : Labels (Free t) ≃ AddChar (Base t) ℂ :=
  Fintype.equivOfCardEq (by simp [Labels, Base, Free, ZMod.card, degree])

theorem mode_card (t : ℕ) : Fintype.card (Modes t) = Nat.factorial (2*t+4) := by
  have nh {A J : Type} [Fintype A] [AddCommGroup A] [Fintype J]
      (e : Labels J ≃ AddChar A ℂ) :
      Nat.card (Class A J) = (Fintype.card J + 1).factorial := by
    rw [Nat.card_eq_fintype_card,card_class e]
  rw [← Nat.card_eq_fintype_card]
  simpa only [Modes, Free, Fintype.card_fin] using nh (marking t)

theorem node_card (t : ℕ) : Fintype.card (Nodes t) = count t := by
  simp [Nodes, Base, Free, ZMod.card, count]

theorem packet_card (t : ℕ) : Fintype.card (packet t) = count t - 1 := by
  rw [tests_card, node_card]

theorem accuracy (t : ℕ) : gap (Modes t) = target t := by
  rw [gap,mode_card]

theorem nature (t : ℕ) : Nontrivial (Nodes t) := by
  apply Fintype.one_lt_card_iff_nontrivial.mp
  rw [node_card]
  exact Nat.one_lt_pow (by omega) (by unfold degree; omega)

theorem all_translates (t : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    (W_R (out (translate t)) (sphere t) j = target t ↔ count t ≤ j) ∧
    (W_M (out (translate t)) (sphere t) j = target t ↔ count t ≤ j) := by
  have := nature t
  have : Nonempty (Modes t) := ⟨normalize (marking t)⟩
  rw [← accuracy,← node_card]
  exact matched_iff (signals t) freq_inj (freq_covers (marking t)) hj

theorem cannot_reduce (t : ℕ) {j : ℕ} (hj : 1 ≤ j) (hj' : j < count t)
    (D : Type) [TopologicalSpace D] (q : D → Pts (translate t))
    (hq : Continuous q) (hs : Function.Surjective q) :
    target t < missGap (Modes t) (packet t) ∧
    (Nonempty (ConnectedComponents (robustLocus (out (translate t) ∘ q))) →
      missGap (Modes t) (packet t) ≤ W_R (out (translate t) ∘ q) (sphere t) j) ∧
    (Nonempty (ConnectedComponents (stableCore (out (translate t) ∘ q))) →
      missGap (Modes t) (packet t) ≤ W_M (out (translate t) ∘ q) (sphere t) j) := by
  have := nature t
  have : Nonempty (Modes t) := ⟨normalize (marking t)⟩
  rw [← accuracy]
  rw [← node_card] at hj'
  exact every_presentation (signals t) (freq_covers (marking t)) hj hj' D q hq hs

end OrbitBudget
