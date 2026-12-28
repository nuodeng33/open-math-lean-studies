module

public import LogRank.MatchTrace

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Match

open Equiv Finset Matrix

variable {H L : Type} [Fintype H] [Fintype L] {g : ℕ}

def Contract (E : Matrix H L ℝ) : Prop :=
  ∀ u : L → ℝ, (E *ᵥ u) ⬝ᵥ (E *ᵥ u) ≤ u ⬝ᵥ u

def rowMove (F : Tensor H L (g+1)) (i : Fin (g+1)) : Tensor H L (g+1) :=
  fun z => F (z.1 ∘ Equiv.swap 0 i,z.2)

private theorem pair_swap_bound {E : Matrix H L ℝ} (hE : Contract Eᵀ)
    (t : H → ℝ) :
    (∑ b : H, ∑ a : H, ∑ c : L, E a c * t b * (E b c * t a)) ≤
      ∑ b, t b * t b := by
  have he := hE t
  refine le_trans (le_of_eq ?_) he
  rw [dotProduct]
  simp only [mulVec, transpose_apply, dotProduct, sum_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun b _ => ?_
  ring

theorem dot_outerSlot_move_le {E : Matrix H L ℝ} (hE : Contract Eᵀ)
    (T : Tensor H L g) (i : Fin g) :
    outerSlot E T ⬝ᵥ rowMove (outerSlot E T) i.succ ≤ mass T := by
  cases g with
  | zero => exact Fin.elim0 i
  | succ g =>
    rw [dotProduct, sum_words_cons, mass, dotProduct, Fintype.sum_prod_type]
    rw [sum_put i, sum_put i]
    refine sum_le_sum fun x _ => ?_
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_le_sum fun y _ => ?_
    simp only [rowMove, swap_cons_put, outerSlot_cons]
    exact pair_swap_bound hE (fun b => T (put i b x,y))

theorem rowPower_succ_le {E : Matrix H L ℝ} (hE : Contract Eᵀ) (g : ℕ) :
    (g+1 : ℝ) * mass (rowPower E (g+1)) ≤
      (mMass E + g) * mass (rowPower E g) := by
  let T := outerSlot E (rowPower E g)
  have ha : mass (rowPower E (g+1)) =
      av (fun i : Fin (g+1) => T ⬝ᵥ rowMove T i) := by
    rw [mass_rowPower]
    change T ⬝ᵥ _ = _
    simp only [dotProduct, av_sum]
    refine sum_congr rfl fun ⟨x,y⟩ _ => ?_
    rw [rowPower_head, ← av_smul]
    rfl
  have hp : (g + 1 : ℝ) ≠ 0 := by positivity
  rw [ha, av, Fintype.card_fin, Nat.cast_add, Nat.cast_one, ← mul_assoc,
    mul_inv_cancel₀ hp, one_mul, Fin.sum_univ_succ]
  have h0 : rowMove T 0 = T := by
    funext ⟨x,y⟩
    simp [rowMove]
  have hh : T ⬝ᵥ T = mMass E * mass (rowPower E g) :=
    mass_outerSlot E (rowPower E g)
  rw [h0, hh, add_mul]
  apply add_le_add_right
  calc
    _ ≤ ∑ _i : Fin g, mass (rowPower E g) :=
      sum_le_sum (fun i _ => dot_outerSlot_move_le hE (rowPower E g) i)
    _ = _ := by simp

end LogRank.Match
