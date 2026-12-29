module

public import LogRank.EvasiveCompetition

/-! A purely linear obstruction. Some selection of at most r rows or columns must lose at least one eighth of its list length in rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Evasive

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

open Sparse

def OneSquare (P : (r n : ℕ) → (Fin (2^n) → Fin (2^n) → Bool) → Prop) : Prop :=
  ∃ A p : ℕ, ∀ r : ℕ, 2 ≤ r → ∃ n ≤ A*height r^p, r ≤ 2^n ∧
    ∀ F : Fin (2^n) → Fin (2^n) → Bool, (commMatrix F).rank = r → P r n F

theorem OneSquare.imp
    {P Q : (r n : ℕ) → (Fin (2^n) → Fin (2^n) → Bool) → Prop}
    (h : OneSquare P)
    (hp : ∀ r n, 2 ≤ r → r ≤ 2^n → ∀ F : Fin (2^n) → Fin (2^n) → Bool,
      (commMatrix F).rank = r → P r n F → Q r n F) : OneSquare Q := by
  obtain ⟨A,p,h⟩ := h
  refine ⟨A,p,fun r hr => ?_⟩
  obtain ⟨n,ha,hm,he⟩ := h r hr
  exact ⟨n,ha,hm,fun F hf => hp r n hr hm F hf (he F hf)⟩

def Crowded (r n : ℕ) (F : Fin (2^n) → Fin (2^n) → Bool) := ¬ Both F r 8

theorem restricted_step (hr : 2 ≤ r) (hm : r ≤ 2^n)
    (hp : ∀ F : Fin (2^n) → Fin (2^n) → Bool, (commMatrix F).rank = r → Crowded r n F)
    [Fintype X] [Fintype Y] (f : X → Y → Bool) (hf : (commMatrix f).rank = r) :
    Direction f (retain 8 r) (2^fee 8 n) := by
  by_contra hn
  obtain ⟨a,e,he,hs⟩ := packed hf hr hm (by decide : 2 ≤ 8) hn
  exact hp _ he hs

theorem claim_of_crowded (hc : OneSquare Crowded) : Claim := by
  obtain ⟨A,p,h⟩ := hc
  apply claim_iff_polyCost.mpr
  refine ⟨80*A+90,p+2,fun X Y _ _ f => ?_⟩
  let R := (bitMatrix f).rank
  have step (r : ℕ) (hr : r ≤ R) (ht : 1 < r) :
      StripStep r (retain 8 r) (2^fee 8 (A*height R^p)) := by
    intro U V _ _ F hf
    by_cases hh : 2 ≤ (bitMatrix F).rank
    · obtain ⟨n,hn,hm,hs⟩ := h _ hh
      have he := hn.trans (Nat.mul_le_mul_left A
        (Nat.pow_le_pow_left (height_mono (hf.trans hr)) p))
      exact (restricted_step hh hm hs F rfl).mono (retain_mono hf)
        (Nat.pow_le_pow_right (by decide) (by unfold fee;omega))
    exact cheap ht (Nat.two_pow_pos _) (by rw [matrix_eq];omega)
  exact (fractional_protocol (by decide : 2 ≤ 8) step X Y f le_rfl).weaken
    (price_bound (height_pos R))

end LogRank.Evasive
