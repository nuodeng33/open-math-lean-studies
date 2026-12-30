module

public import LogRank.TurnsStage

/-! A common schedule for all tables at a given rank cap, in either orientation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Turns

open Finset Real
open scoped Classical
variable {X Y U V : Type} {a b k m n d r s t w : ℕ} {f : X → Y → Bool}

open LogRankConjecture

/-- The schedule is fixed before either input type or the table is chosen. -/
def Universal (l : List ℕ) (r : ℕ) : Prop :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
    (commMatrix f).rank ≤ r → Play l f

theorem Universal.both {l : List ℕ} (h : Universal l r) [Fintype X] [Fintype Y]
    (hr : (commMatrix f).rank ≤ r) :
    Play l f ∧ Play l (Function.swap f) ∧ Computes f (l.sum+1) := by
  have hh := h _ _ f hr
  refine ⟨hh,h _ _ _ ?_,hh.computes⟩
  change (commMatrix f).transpose.rank ≤ _
  rwa [Matrix.rank_transpose]

theorem general (m : ℕ) (hb : 0 < b) (hw : 2*b*(d+1) ≤ w)
    (hh : height r ≤ w) (hd : ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
      (commMatrix f).rank ≤ r → detCommComplexity f ≤ d)
    (hr : r * height r ≤ b^m * w^2) : Universal (schedule m w) r :=
  fun X Y _ _ f he => stages m hb hw f he (hd X Y f he) hh hr

theorem by_power (hk : 2 ≤ k) (hb : 0 < b) (hr : r ≤ b^k) (hh : height r ≤ d)
    (hd : ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
      (commMatrix f).rank ≤ r → detCommComplexity f ≤ d) :
    Universal (schedule (k-2) (2*b*(d+1))) r := by
  have h : d+1 ≤ 2*b*(d+1) := Nat.le_mul_of_pos_left _ (by positivity)
  apply general _ hb le_rfl (by omega) hd
  apply (Nat.mul_le_mul hr (hh.trans (Nat.le_succ _))).trans
  have he : b^k = b^(k-2)*b^2 := by rw [← pow_add,Nat.sub_add_cancel hk]
  rw [he,mul_assoc,mul_pow,mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by decide))
    (Nat.le_self_pow (by decide) _))

end LogRank.Turns
