module

public import TR03.Packed
public import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Cyclic arrangement of a sorted spectrum. The lightest column total
dominates all column contrast totals and every scaled leftover coordinate. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
open Finset
variable {n t p b : ℕ}

abbrev Layout (t p b : ℕ) := Space (Fin (t+1)) (Fin p) (Fin b)

def flatten (hn : (t+1)*p+b = n) : Layout t p b ≃ Fin n :=
  ((Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv).trans (finCongr hn)

def arrange (l : Fin n → ℝ) (hn : (t+1)*p+b = n) : Layout t p b ≃ Fin n :=
  (flatten hn).trans (Tuple.sortDesc l)

theorem order_arrange (l : Fin n → ℝ) (hn : (t+1)*p+b = n) (x y : Layout t p b)
    (h : (flatten hn x).val ≤ (flatten hn y).val) :
    (l ∘ arrange l hn) y ≤ (l ∘ arrange l hn) x :=
  Tuple.antitone_sortDesc l (show flatten hn x ≤ flatten hn y from h)

theorem skip_first (f : Fin (t+1) → ℝ) :
    ∑ j ∈ univ.erase (0 : Fin (t+1)), f j = ∑ i : Fin t, f i.succ := by
  have he := add_sum_erase univ f (mem_univ (0 : Fin (t+1)))
  rw [Fin.sum_univ_succ] at he
  exact add_left_cancel he

theorem arrangement {l : Fin n → ℝ} (hl : Positive l) (hp : 0 < p)
    (hn : (t+1)*p+b = n) :
    ∃ a : ℝ, 0 < a ∧
      (∀ i : Fin p, a ≤ mass (l ∘ arrange l hn) i) ∧
      (∀ i : Fin p, Flat.contrast 0 (l ∘ arrange l hn) i ≤ a) ∧
      ∀ j : Fin b, (Fintype.card (Fin (t+1)) : ℝ) * l (arrange l hn (.inr j)) ≤ a := by
  let last : Fin p := ⟨p-1,by omega⟩
  let v := l ∘ arrange l hn
  have hv (i) : 0 < v i := hl _
  refine ⟨mass v last,sum_pos (fun _ _ => hv _) univ_nonempty,?_,?_,?_⟩
  · intro i
    refine sum_le_sum fun j _ => order_arrange l hn _ _ ?_
    change i.val + p * j.val ≤ last.val + p * j.val
    dsimp only [last]; omega
  · intro i
    unfold Flat.contrast mass
    rw [skip_first,Fin.sum_univ_castSucc]
    refine le_trans (b := ∑ u : Fin t, v (.inl (u.castSucc,last))) ?_
      (le_add_of_nonneg_right (hv _).le)
    refine sum_le_sum fun j _ => order_arrange l hn _ _ ?_
    change last.val + p * j.val ≤ i.val + p * (j.val + 1)
    rw [Nat.mul_add,Nat.mul_one]
    omega
  intro j
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun i _ => order_arrange l hn _ _ ?_
  change last.val + p * i.val ≤ (t+1)*p + j.val
  have hu := Nat.mul_le_mul_left p (show i.val+1 ≤ t+1 from i.isLt)
  rw [Nat.mul_add,Nat.mul_one,mul_comm p (t+1)] at hu
  omega

end TR03
