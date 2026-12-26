module

public import TR03.Covariance
public import TR03.Lower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The worst gap at fixed smaller dimension is equivalent, up to an absolute
factor, to the balanced instance. This is an upper transfer for each given
size pair. The reverse inequality below concerns a supremum over size pairs. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
open Finset
variable {n k r : ℕ}

theorem all_spectra (hk : 2 ≤ k) (hn : k+2 ≤ n) (hr : min k (n-k) = r)
    {l : Fin n → ℝ} (hl : Positive l) :
    ∃ p : Fin (2*r) → ℝ, Positive p ∧
      y k l / x k l ≤ (260/3:ℝ) * (y r p / x r p) := by
  rcases le_total k (n-k) with h|h
  · rw [min_eq_left h] at hr
    subst r
    exact covariance_to_balanced hl hk (by omega)
  rw [min_eq_right h] at hr
  obtain ⟨p,hp,he⟩ := spectrum_to_balanced (k := k) (m := r) hl (by omega) (by omega) (by omega)
  have ht : r < Fintype.card (Fin (2*r)) := by rw [Fintype.card_fin]; omega
  exact ⟨p,hp,he.trans (mul_le_mul_of_nonneg_right (by norm_num : (40:ℝ) ≤ 260/3)
    (div_nonneg (y_pos hp ht).le (x_pos hp ht).le))⟩

theorem balanced_reduction (hk : 2 ≤ k) (hn : k+2 ≤ n) (hr : min k (n-k) = r) :
    R n k ≤ (260/3:ℝ) * R (2*r) r := by
  have hp : Positive (fun _ : Fin n => (1:ℝ)) := fun _ => one_pos
  refine csSup_le ⟨_,_,hp,rfl⟩ ?_
  rintro _ ⟨l,hl,rfl⟩
  obtain ⟨p,hu,he⟩ := all_spectra hk hn hr hl
  exact he.trans (mul_le_mul_of_nonneg_left (ratio_le_R (by omega) hu) (by norm_num))

def sizeClass (r : ℕ) : Set ℝ :=
  {x | ∃ n k : ℕ, 2 ≤ k ∧ k+2 ≤ n ∧ min k (n-k) = r ∧ x = R n k}

theorem envelope (hr : 2 ≤ r) :
    R (2*r) r ≤ sSup (sizeClass r) ∧ sSup (sizeClass r) ≤ (260/3:ℝ)*R (2*r) r := by
  have he : R (2*r) r ∈ sizeClass r := ⟨2*r,r,hr,by omega,by omega,rfl⟩
  have hu : (260/3:ℝ)*R (2*r) r ∈ upperBounds (sizeClass r) := by
    rintro _ ⟨n,k,hk,hn,hr',rfl⟩
    exact balanced_reduction hk hn hr'
  exact ⟨le_csSup ⟨_,hu⟩ he,csSup_le ⟨_,he⟩ hu⟩

theorem unconditional_bounds (hk : 2 ≤ k) (hn : k+2 ≤ n) :
    3 * (k+1:ℝ) / (2 * (k+2:ℝ)) ≤ R n k ∧
    R n k ≤ (260/3:ℝ) * R (2*min k (n-k)) (min k (n-k)) :=
  ⟨ratio_lower hn,balanced_reduction hk hn rfl⟩

theorem balanced_transfer {C : ℝ}
    (h : ∀ j : ℕ, 2 ≤ j → R (2*j) j ≤ C * Real.sqrt j)
    (hk : 2 ≤ k) (hn : k+2 ≤ n) :
    R n k ≤ (260/3:ℝ)*C*Real.sqrt (min k (n-k) : ℕ) := by
  rw [mul_assoc]
  exact (balanced_reduction hk hn rfl).trans (mul_le_mul_of_nonneg_left
    (h _ (by omega)) (by norm_num))

end TR03
