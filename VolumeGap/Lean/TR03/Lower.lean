module

public import TR03.Spike
public import TR03.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Uniform lower bound in the original positive-spectrum problem.
We close a scalar polynomial inequality. No inverse, minimizer or
orientation is passed to a singular limit. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
open Matrix Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n k m : ℕ}

theorem bump_cont (S : Finset ι) (j : ℕ) :
    Continuous fun t => elem univ j (bump S t) := by
  refine continuous_finsetSum _ fun I _ => continuous_finsetProd _ fun i _ => ?_
  exact continuous_const.add continuous_id

theorem close_at_zero {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t, 0 < t → f t ≤ g t) : f 0 ≤ g 0 := by
  have hr : Set.Ioi 0 ⊆ {t | f t ≤ g t} := fun t ht => h t ht
  exact closure_minimal hr (isClosed_le hf hg) (show (0:ℝ) ∈ closure (Set.Ioi 0) by rw [closure_Ioi]; exact le_rfl)

/-- The concentration spectrum is positive for every t > 0. Only this
polynomial inequality, with no division, will be used at t = 0. -/
theorem spike_polynomial (S : Finset (Fin n)) (hs : S.card = m+2)
    (hn : k + (m+2) = n) (t : ℝ) (ht : 0 < t) :
    3 * (k+1 : ℝ) * elem univ (m+1) (bump S t) ≤
    R n k * (2 * (k+2 : ℝ) * (m+2 : ℝ)) * elem univ (m+2) (bump S t) := by
  have hk : k < n := by omega
  have hi : k + (m+2) = Fintype.card (Fin n) := by simpa using hn
  have hl := bump_pos S ht
  have hc := spike_cap S hs hi ht
  have hx := x_pos (recip_pos hl) (show k < Fintype.card (Fin n) by simpa using hk)
  have hr := (div_le_iff₀ hx).mp (ratio_le_R hk (recip_pos hl))
  have hm := mul_le_mul_of_nonneg_left hc (zero_le_one.trans (R_basic hk).1)
  have he : 3 * y k (recip (bump S t)) ≤ R n k * (2 * (k+2 : ℝ) * (m+2 : ℝ)) := by
    linarith only [hm,hr]
  rw [y_compl (recip_pos hl) hi (by omega), recip_recip,show m+2-1 = m+1 by omega,
    ← mul_assoc,← mul_div_assoc] at he
  exact (div_le_iff₀ (elem_top_pos hl (by omega))).mp he

theorem lower_aux (hn : k + (m+2) = n) :
    3*(k+1:ℝ) ≤ R n k * (2*(k+2:ℝ)) := by
  obtain ⟨S,hs⟩ := powersetCard_nonempty.mpr
    (show m+2 ≤ (univ : Finset (Fin n)).card by rw [card_univ,Fintype.card_fin]; omega)
  have hh := (mem_powersetCard.mp hs).2
  have hc := close_at_zero (continuous_const.mul (bump_cont S (m+1)))
    (continuous_const.mul (bump_cont S (m+2))) (spike_polynomial S hh hn)
  have he : bump S 0 = mask S := funext fun i => add_zero (mask S i)
  simp only [Pi.mul_apply] at hc
  rw [he,elem_mask,elem_mask,hh,Nat.choose_self,Nat.cast_one,mul_one,
    Nat.choose_succ_self_right,Nat.cast_add,Nat.cast_add,Nat.cast_one] at hc
  exact le_of_mul_le_mul_right (by linarith only [hc]) (by positivity : (0:ℝ) < m+2)

/-- For the full range 1 ≤ k ≤ n-2, a dimension-uniform lower bound. -/
theorem ratio_lower (hk : k+2 ≤ n) : 3 * (k+1:ℝ) / (2 * (k+2:ℝ)) ≤ R n k := by
  obtain ⟨m,hm⟩ : ∃ m, k + (m+2) = n := ⟨n-k-2,by omega⟩
  exact (div_le_iff₀ (by positivity)).mpr (lower_aux hm)

theorem strict_gap (hk : 2 ≤ k) (hn : k+2 ≤ n) : 1 < R n k := by
  refine lt_of_lt_of_le ?_ (ratio_lower hn)
  rw [lt_div_iff₀ (by positivity)]
  have : (2:ℝ) ≤ k := by exact_mod_cast hk
  linarith

theorem strict_spectrum (hk : 2 ≤ k) (hn : k+2 ≤ n) :
    ∃ l : Fin n → ℝ, Positive l ∧ x k l < y k l := by
  by_contra! hh
  have ht : k < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have hp : Positive (fun _ : Fin n => (1:ℝ)) := fun _ => one_pos
  refine (strict_gap hk hn).not_ge (csSup_le ⟨_,_,hp,rfl⟩ ?_)
  rintro _ ⟨l,hl,rfl⟩
  exact (div_le_iff₀ (x_pos hl ht)).mpr (by rw [one_mul]; exact hh l hl)

end TR03
