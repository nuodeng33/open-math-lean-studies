module

public import LogRank.SliceLift

/-! A single polynomial-rank test table works against all augmentations within any fixed sublinear power of its own rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Slice

open Finset Matrix Module Switchboard Axis Fibre LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q u a b c d h k m n r p : ℕ}


def wide (r : ℕ) := 2^(height r+42)
def cost (r n : ℕ) := (n+1)*(height r+42)+44

theorem wide_pos (r : ℕ) : 0 < wide r := Nat.two_pow_pos _

theorem arity_eq (a : ℕ) : arity a = 2^42*a := by unfold arity; ring

theorem fees (r n : ℕ) :
    height (wide r) + height (arity ((wide r)^n)) = cost r n := by
  rw [arity_eq,wide,← pow_mul,← pow_add]
  simp only [height,Nat.log_pow (by decide : 1 < 2),cost]
  ring

theorem ceiling [Fintype X] [Fintype Y] (f : X → Y → Bool) (n : ℕ)
    (hr : (commMatrix f).rank ≤ r) :
    (commMatrix (bundle (wide r) (arity (wide r^n)) f)).rank ≤ wide r^(n+3) := by
  have hr' : r ≤ wide r :=
    (lt_two_height r).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have ht : 2^42 ≤ wide r := Nat.pow_le_pow_right (by decide) (by omega)
  apply (rank_bundle _ _ f).trans
  rw [arity_eq]
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right (wide r^n) ht))
    (hr.trans hr')).trans_eq
  rw [pow_add]
  ring

theorem power_slack {d r s n : ℕ} (hd : d^(n+3) ≤ r^n) (hr : r ≤ s^(n+3)) :
    d ≤ s^n := by
  apply (Nat.pow_le_pow_iff_left (by omega : n+3 ≠ 0)).mp
  rw [← pow_mul,mul_comm n,pow_mul]
  exact hd.trans (Nat.pow_le_pow_left hr n)

def Stays [Fintype X] [Fintype Y] [Fintype J]
    (f : X → Y → Bool) (F : Z → J → Bool) (n s : ℕ) :=
  ∀ {A B I : Type} [Fintype B] [Fintype I] (M : A → B → Bool) (ℓ : Z → A) (e : J → B)
    (T : I → B → B), Common T → (∀ x y, M (ℓ x) (e y) = F x y) →
    ((commMatrix M).rank - (commMatrix F).rank)^(n+3) ≤ (commMatrix F).rank^n →
    ∃ E : Finset I, 2^s * E.card ≤ Fintype.card I ∧
      ∀ i ∉ E, Occurs f (Translates.change (T i) M)

end LogRank.Slice
