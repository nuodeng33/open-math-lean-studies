module

public import LogRank.FlexibleLaws

/-! A probability rectangle forces both marginals to be large.
This does not require independence or a lower bound on cell mass. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Coupling

open Unified LogRank.Positive Finset
variable {I : Type} [Fintype I] {p q : I → ℝ} {w : I → I → ℝ} {g : I → I → Bool}
    {H C : ℕ}

theorem prior_card (hp : Prior p (base H)) (hh : 0 < H)
    (S : Finset I) (hu : 1 ≤ (2:ℝ)^(H^2)*∑ x ∈ S, p x) :
    Fintype.card I ≤ 2^(price H)*S.card := by
  have hx := sum_le_sum (s := S) (fun x _ => hp.bound x)
  rw [← mul_sum,sum_const,nsmul_eq_mul] at hx
  have ha : (Fintype.card I:ℝ) ≤ (2:ℝ)^(H^2)*(base H:ℝ)*S.card := by
    apply (le_mul_of_one_le_right (Nat.cast_nonneg _) hu).trans
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq (by ring)
  have he : 2^(H^2)*base H ≤ 2^(price H) := by
    unfold base price
    rw [← pow_add]
    have hs := Nat.pow_le_pow_right hh (by decide : 1 ≤ 6)
    rw [pow_one] at hs
    have := Nat.pow_le_pow_right hh (by decide : 2 ≤ 6)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact le_trans (by exact_mod_cast ha) (Nat.mul_le_mul_right S.card he)

theorem law_heavy (h : Guard g H) (hs : Function.swap g = g)
    (hp : Prior p (base H)) (hq : Prior q (base H))
    (hw : Law g H p q C w) : Heavy g H w := by
  intro S T ht
  apply rank_box h hs
  · apply prior_card hp h.pos
    rw [← hw.left]
    exact ht.trans (mul_le_mul_of_nonneg_left
      (sum_le_sum fun x (_ : x ∈ S) => sum_le_sum_of_subset_of_nonneg
        (f := w x) (subset_univ T) (fun y _ _ => hw.pos x y)) (by positivity))
  apply prior_card hq h.pos
  rw [← hw.right]
  unfold box at ht
  rw [sum_comm] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun y (_ : y ∈ T) => sum_le_sum_of_subset_of_nonneg
      (f := fun x => w x y) (subset_univ S) (fun x _ _ => hw.pos x y)) (by positivity))

def uniform (I : Type) [Fintype I] (_ : I) : ℝ := (Fintype.card I:ℝ)⁻¹

theorem uniform_prior [Nonempty I] (hh : 0 < H) : Prior (uniform I) (base H) := by
  have hp : 0 < (Fintype.card I:ℝ) := by positivity
  refine ⟨fun _ => inv_nonneg.mpr hp.le,?_,fun _ => ?_⟩
  · simp only [uniform,sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ hp.ne']
  rw [uniform,mul_inv_cancel₀ hp.ne']
  exact_mod_cast (show 1 ≤ base H by have := (sizes hh).1; omega)

end LogRank.Coupling
