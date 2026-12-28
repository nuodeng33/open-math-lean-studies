module

public import LogRank.SelectorPatterns

/-! At most one class outside the selected tests, and one
per distinct internal address word inside each of them. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Contexts.Selector

open Finset Address
variable {X : Type} [DecidableEq X] [Fintype X] {g : X → X → Bool}
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty X] {c : X ↪ (J → Bool)}
variable {K : Type} [Fintype K] {H : K → Finset (J ⊕ X)}
    {p q s d m : ℕ}

omit [Fintype K] [Fintype X] [Fintype J] [Nonempty X] [DecidableEq X] [DecidableEq J] in
theorem label_classes {a : Fin m → K} (h : HitList H g a)
    (u : Fin m → X → Fin s)
    (hu : ∀ i x y, Sum.inr x ∈ H (a i) → Sum.inr y ∈ H (a i) →
      u i x = u i y → g x y = true) :
    Clusters g (m*s+1) := by
  classical
  let P : X → Option (Fin m × Fin s) → Prop := fun x z => match z with
    | none => ¬ ∃ i, Sum.inr x ∈ H (a i)
    | some (i,t) => Sum.inr x ∈ H (a i) ∧ u i x = t
  have hp (x : X) : ∃ z, P x z := by
    by_cases hx : ∃ i, Sum.inr x ∈ H (a i)
    · obtain ⟨i,hi⟩ := hx
      exact ⟨some (i,u i x),hi,rfl⟩
    exact ⟨none,hx⟩
  choose c hc using hp
  let e := Fintype.equivFinOfCardEq (α := Option (Fin m × Fin s)) (n := m*s+1) (by simp)
  refine ⟨fun x => e (c x),fun x y he => ?_⟩
  have hx := hc x
  have hy : P y (c x) := (e.injective he).symm ▸ hc y
  cases hz : c x with
  | none =>
    rw [hz] at hx hy
    apply Bool.eq_true_of_not_eq_false
    intro h₀
    exact (h.2 x y h₀).elim hx hy
  | some z =>
    rw [hz] at hx hy
    exact hu _ x y hx.1 hy.1 (hx.2.trans hy.2.symm)

theorem prices (hg : ∀ x, g x x = true)
    (hd : Describes g (addr g) (gates (read c) (word c)) H) :
    Clusters g ((bitMatrix (failures (gates (read c) (word c)) H)).rank *
      (bitMatrix (matchesAt (addr g) H)).rank + 1) := by
  obtain ⟨m,hm,a,ha⟩ := bill hd
  choose u hu using fun i => encode_test H g (a i)
  refine (label_classes ha u ?_).mono (Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) 1)
  intro i x y hx _ he
  exact (congrFun (hu i x y he) ⟨x,hx⟩).symm.trans (hg x)

end LogRank.Contexts.Selector
