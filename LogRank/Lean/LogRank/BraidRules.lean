module

public import LogRank.BraidAxis

/-! The same actual observations test all programs at once. The
exception sets may be chosen separately for every program. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Braid

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Greedy Echo
variable {X Y Z I E : Type} {f : X → Y → Bool} {a b d h k m n r s t u : ℕ}
variable {W : Submodule ℝ (Y → ℝ)} {v w : Y → ℝ} {A B : Finset Y}

variable [Fintype Y] {l : Fin t → X}

def Tests (f : X → Y → Bool) (W : Submodule ℝ (Y → ℝ)) (l : Fin t → X) :=
  let price := charge (bitMatrix f).rank t
  (∀ p q : (Fin t → Bool) → Y → ℝ, (∀ b, p b ∈ W) → (∀ b, q b ∈ W) → p ≠ q →
    Fintype.card Y ≤ price*(univ.filter fun y => readWord f l p y ≠ readWord f l q y).card) ∧
  (∀ p : (Fin t → Bool) → Y → ℝ, (∀ b, p b ∈ W) →
    price*(misses (readWord f l p)).card < Fintype.card Y → ∀ b y, Bit (p b y)) ∧
  (∀ v ∈ W, ∀ c : (Fin t → Bool) → ℝ,
    price*(misses (fun y => v y+c (reply f l y))).card < Fintype.card Y →
    (∀ b y, Bit (v y+c b)) ∧ ((∀ b b', c b = c b') ∨ ∀ y y', v y = v y')) ∧
  ∀ v ∈ W, ∀ c : Fin t → ℝ, c ≠ 0 →
    price*(misses (fun y => v y + weight c (reply f l y))).card < Fintype.card Y →
      Literal v c

theorem tests [Nonempty Y] (hl : Preserves f W l) (h₁ : 1 ∈ W) :
    Tests f W l := by
  refine ⟨fun _ _ => distance hl,fun _ => binary hl h₁,fun _ => additive hl h₁,?_⟩
  intro v hv c hn h
  exact axis (additive hl h₁ hv (weight c) h).1 hn

def rigid (f : X → Y → Bool) (k : ℕ) :=
  let r := (bitMatrix f).rank
  64+46*k ≤ r ∧
  ∀ (I : Type) [Fintype I], Fintype.card I ≤ r^k →
    ∀ U : I → Submodule ℝ (Y → ℝ), (∀ i, finrank ℝ (U i) ≤ k+1) →
      (∀ i, U i ≤ forms f 1) → (∀ i, 1 ∈ U i) →
    ∃ l : Fin r ↪ X, LinearIndependent ℝ ((bitMatrix f).row ∘ l) ∧
      ∀ e : Fin k ↪ Fin r, ∀ i, Preserves f (U i) (l ∘ e) ∧ Tests f (U i) (l ∘ e)

theorem rules [Fintype X] (hc : Stable f 2 (64+46*k)) (hr : 2 ≤ (bitMatrix f).rank) :
    rigid f k := by
  let _ := hc.right
  have hh := stable_size hc hr
  refine ⟨hh,?_⟩
  intro I _ hi U hw hu h₁
  obtain ⟨l,hl,he⟩ := basis (t:=k) hc (by omega) (by omega) (by omega)
    (by omega) hi U hw hu (by omega)
  exact ⟨l,hl,fun e i => ⟨he e i,tests (he e i) (h₁ i)⟩⟩

end LogRank.Braid
