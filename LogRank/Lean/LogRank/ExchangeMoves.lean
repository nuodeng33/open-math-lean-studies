module

public import LogRank.ExchangeLocal

/-! Inserting a particle at one named position. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Exchange

open Finset Matrix Moment Compression
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

variable {B : Type} [DecidableEq B]

def changeAt (b : B) (p : J × (B → J)) :=
  (p.2 b,Function.update p.2 b p.1)

omit [Fintype J] in
theorem twice (b : B) (p : J × (B → J)) : changeAt b (changeAt b p) = p := by
  simp [changeAt]

def move (b : Option B) : (J × (B → J)) ≃ (J × (B → J)) :=
  match b with
  | none => Equiv.refl _
  | some i => ⟨changeAt i,changeAt i,twice i,twice i⟩

omit [Fintype J] in
theorem exchange_places {b c : B} (h : b ≠ c) (p : J × (B → J)) :
    (changeAt b (changeAt c p)).1 = (changeAt b p).1 ∧
    (changeAt b (changeAt c p)).2 = (changeAt b p).2 ∘ Equiv.swap b c := by
  simp only [changeAt,Function.update_of_ne h]
  refine ⟨trivial,?_⟩
  funext a
  by_cases hb : a = b
  · subst a
    simp [Ne.symm h]
  by_cases hc : a = c
  · subst a
    simp [Ne.symm h]
  simp [hb,hc,Equiv.swap_apply_of_ne_of_ne hb hc]

def pull (b : Option B) (p : (J × (B → J)) × I → ℝ) :=
  p ∘ Equiv.prodCongr (move b) (Equiv.refl I)

omit [Fintype I] [Fintype J] in
theorem pull_apply (b : Option B) (p : (J × (B → J)) × I → ℝ) (x : (J × (B → J)) × I) :
    pull b p x = p (move b x.1,x.2) := rfl

variable [Fintype B]

theorem pull_pair (b : Option B) (p q : (J × (B → J)) × I → ℝ) :
    pull b p ⬝ᵥ pull b q = p ⬝ᵥ q :=
  Equiv.sum_comp (Equiv.prodCongr (move b) (Equiv.refl I)) (fun i => p i*q i)

end LogRank.Exchange
