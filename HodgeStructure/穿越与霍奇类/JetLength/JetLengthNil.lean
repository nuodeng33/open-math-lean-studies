import JetLengthEquality
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.LocalRing.Basic

namespace JetLength
open Finset
variable {K B I J : Type} [Field K] [DecidableEq I] {v : J → B → I → K}

theorem common_base (x : choice v) (a b : B) : observe v x a ∅ = observe v x b ∅ := by
  suffices ∀ f ∈ profile v, f a ∅ = f b ∅ from this _ (recover x).1
  intro f hf
  induction hf using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨s,rfl⟩ := hy
    cases s with
    | nil => rfl
    | cons j s => simp [row,step]
  | zero => rfl
  | add _ _ _ _ ha hb => simp [ha,hb]
  | smul _ _ _ ha => simp [ha]

theorem peel {f g : Faces B I K} {d : ℕ} (hz : ∀ b, f b ∅ = 0) (hg : Starts d g) :
    Starts (d+1) (blend f g) := by
  intro b S hs
  apply sum_eq_zero
  intro T ht
  have hc := card_sdiff_add_card_eq_card (mem_powerset.mp ht)
  by_cases he : T.card = 0
  · rw [card_eq_zero.mp he,hz,zero_mul]
  rw [hg b (S \ T) (by omega),mul_zero]

theorem zero_power (x : choice v) (a : B) (ha : observe v x a ∅ = 0) (d : ℕ) :
    Starts d (observe v (x^d)) := by
  induction d with
  | zero => exact fun _ _ h => (Nat.not_lt_zero _ h).elim
  | succ d ih =>
    rw [pow_succ',observe_mul]
    exact peel (fun b => (common_base x b a).trans ha) ih

theorem nil_at_zero [Fintype I] (x : choice v) (a : B)
    (ha : observe v x a ∅ = 0) : x^(Fintype.card I+1) = 0 := by
  apply observe_inj v
  rw [map_zero]
  ext b S
  exact zero_power x a ha _ b S (Nat.lt_succ_of_le (card_le_univ S))

end JetLength
