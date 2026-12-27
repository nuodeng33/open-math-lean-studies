module

public import TR03.HardCommon
public import TR03.Clip
public import TR03.Pointwise
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Unconditional upper bounds for the TR-03 quantifiers, including the small complement regime. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Hard
open Matrix Finset
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {k n : ℕ} {l : ι → ℝ}

theorem balanced_cost (hl : Positive l) (h : Fintype.card ι = 2*k) (hk : 64 ≤ k) :
    k * Clip.b k l ≤ x k l := by
  by_contra! hx
  have hn : k < Fintype.card ι := by omega
  obtain ⟨H,p,h₁,h₂,h₃,h₄,h₅,hh,ht⟩ := Clip.clip l hl h hk hx
  have w : Window H.card k p := ⟨by omega,h₅,h₁,h₂,h₃,h₄⟩
  exact hx.not_ge (simultaneous hl h (Clip.a_pos hl hn) (Clip.b_pos hl hn)
    hh (Clip.budget_quarter hl hn) ht w)

theorem balanced_spectrum (hl : Positive l) (h : Fintype.card ι = 2*k) (hk : 1 ≤ k) :
    y k l ≤ 2^22 * Real.sqrt k * x k l := by
  have hn : k < Fintype.card ι := by omega
  by_cases he : 64 ≤ k
  · exact (Clip.y_le hl hn he).trans
      (mul_le_mul_of_nonneg_left (balanced_cost hl h he) (by positivity))
  refine (y_le_mul_x hl hn.le).trans (mul_le_mul_of_nonneg_right ?_ (x_pos hl hn).le)
  have hlo : 1 ≤ Real.sqrt k := Real.one_le_sqrt.mpr (by exact_mod_cast hk)
  have hhi : (k : ℝ) < 64 := by exact_mod_cast lt_of_not_ge he
  linarith only [hlo,hhi]

theorem balanced (hk : 1 ≤ k) :
    R (2*k) k ≤ 2^22 * Real.sqrt k := by
  have hp : Positive (fun _ : Fin (2*k) => (1:ℝ)) := fun _ => one_pos
  refine csSup_le ⟨_,_,hp,rfl⟩ ?_
  rintro _ ⟨l,hl,rfl⟩
  have hn : k < Fintype.card (Fin (2*k)) := by rw [Fintype.card_fin]; omega
  exact (div_le_iff₀ (x_pos hl hn)).mpr (balanced_spectrum hl (Fintype.card_fin _) hk)

theorem joint (hk : 1 ≤ k) (hn : k+2 ≤ n) :
    R n k ≤ (260/3:ℝ) * 2^22 * Real.sqrt (min k (n-k) : ℕ) := by
  by_cases h : 2 ≤ k
  · exact balanced_transfer (fun _ hj => balanced (by omega)) h hn
  have he := (R_basic (show k < n by omega)).2
  rw [show min k (n-k) = 1 by omega,Nat.cast_one,Real.sqrt_one]
  refine he.trans ?_
  rw [show k = 1 by omega]
  norm_num

theorem spectrum (hk : 1 ≤ k) (hn : k+2 ≤ n) {w : Fin n → ℝ} (hw : Positive w) :
    y k w ≤ (260/3:ℝ) * 2^22 * Real.sqrt (min k (n-k) : ℕ) * x k w :=
  (div_le_iff₀ (x_pos hw (by rw [Fintype.card_fin];omega))).mp
    ((ratio_le_R (by omega) hw).trans (joint hk hn))

end TR03.Hard
