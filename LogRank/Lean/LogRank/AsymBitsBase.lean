module

public import LogRank.AsymBase

/-! Count bits separately on the original binary tree. The maximizing
path is allowed to depend on which party is charged. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Asym

open Finset LogRankConjecture
open scoped Classical
variable {X Y I : Type} {a b c d t k h q r B : ℕ} {f : X → Y → Bool}

/-- False counts Alice's bits, true counts Bob's bits. -/
def sent (right : Bool) : Protocol X Y → ℕ
  | .leaf _ => 0
  | .sendLeft _ next => (if right then 0 else 1) +
      max (sent right (next false)) (sent right (next true))
  | .sendRight _ next => (if right then 1 else 0) +
      max (sent right (next false)) (sent right (next true))

theorem depth_le (P : Protocol X Y) : P.depth ≤ sent false P + sent true P := by
  induction P with
  | leaf _ => exact le_rfl
  | sendLeft _ next ih =>
    have h₁ := ih false
    have h₂ := ih true
    simp only [Protocol.depth,sent,Bool.false_eq_true,ite_false,ite_true]
    omega
  | sendRight _ next ih =>
    have h₁ := ih false
    have h₂ := ih true
    simp only [Protocol.depth,sent,Bool.false_eq_true,ite_false,ite_true]
    omega

def Within (f : X → Y → Bool) (a b : ℕ) : Prop :=
  ∃ P : Protocol X Y, P.eval = f ∧ sent false P ≤ a ∧ sent true P ≤ b

theorem Within.mono (h : Within f a b) (ha : a ≤ c) (hb : b ≤ d) : Within f c d := by
  obtain ⟨P,he,h₁,h₂⟩ := h
  exact ⟨P,he,h₁.trans ha,h₂.trans hb⟩

theorem Within.computes (h : Within f a b) : Computes f (a+b) := by
  obtain ⟨P,he,h₁,h₂⟩ := h
  exact ⟨P,he,(depth_le P).trans (Nat.add_le_add h₁ h₂)⟩

private theorem flip (P : Protocol X Y) :
    ∃ Q : Protocol Y X, Q.eval = Function.swap P.eval ∧ ∀ s, sent s Q = sent (!s) P := by
  induction P with
  | leaf c => exact ⟨.leaf c,rfl,fun _ => rfl⟩
  | sendLeft g next ih =>
    choose Q he hs using ih
    refine ⟨.sendRight g Q,?_,?_⟩
    · funext y x
      simp only [Protocol.eval,he,Function.swap]
    intro s
    cases s <;> simp [sent,hs]
  | sendRight g next ih =>
    choose Q he hs using ih
    refine ⟨.sendLeft g Q,?_,?_⟩
    · funext y x
      simp only [Protocol.eval,he,Function.swap]
    intro s
    cases s <;> simp [sent,hs]

theorem Within.swap (h : Within f a b) : Within (Function.swap f) b a := by
  obtain ⟨P,rfl,h₁,h₂⟩ := h
  obtain ⟨Q,he,hs⟩ := flip P
  exact ⟨Q,he,(hs false).trans_le h₂,(hs true).trans_le h₁⟩

end LogRank.Asym
