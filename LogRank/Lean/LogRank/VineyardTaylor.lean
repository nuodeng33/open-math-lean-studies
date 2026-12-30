module

public import LogRank.VineyardTaylorSlope
public import LogRank.VineyardTaylorTail

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Vineyard

open Finset Matrix Real Compression Square
open scoped Classical

variable {I J : Type} [Fintype I] {m n D : ℕ} {a : I → ℝ}

/-- Isolate the constant and linear coefficients. The last displayed word
length is past the cutoff and its coefficient is zero. -/
theorem value_split (G : Series I) (hz : ∀ n, D < n → G n = 0) (z : I → ℝ) :
    value D G z = G 0 default + z ⬝ᵥ coeff₁ G +
      ∑ n : Fin D, ∑ w, G (n.val+2) w * ∏ i, z (w i) := by
  have hu : value (D+1) G z = value D G z := by
    rw [value,value,sum_range_succ,hz _ (Nat.lt_succ_self D)]
    simp
  rw [← hu]
  change (∑ n ∈ range (D+1+1), Taylor.form (G n) z) =
    G 0 default + z ⬝ᵥ coeff₁ G + ∑ n : Fin D, Taylor.form (G (n.val+2)) z
  have h0 : Taylor.form (G 0) z = G 0 default := by simp [Taylor.form]
  rw [sum_range_succ',sum_range_succ',Fin.sum_univ_eq_sum_range
    (fun n => Taylor.form (G (n+2)) z),h0,Taylor.form_one]
  ring

/-- Translate an arbitrary ordered coefficient series and control both
the directional differential and the full weighted remainder. -/
theorem taylor (D : ℕ) (F : Series I) (ha : en a ≤ 1) :
    ∃ G : Series I,
      (∀ n, D < n → G n = 0) ∧
      (∀ z, value D F (z-a) = value D G z) ∧
      (∀ z, HasDerivAt (fun h : ℝ => value D F (h • z - a)) (z ⬝ᵥ coeff₁ G) 0) ∧
      en (coeff₁ G) ≤ ((D:ℝ)+1)^3 * ∑ n ∈ range (D+1), en (F n) ∧
      ∀ t : ℝ, 0 < t → (1+t)^D ≤ 4 →
        (∑ n : Fin D, t^(2*(n.val+1)) * en (G (n.val+2))) ≤
          16*t^2*((D:ℝ)+1)^5 * ∑ n ∈ range (D+1), en (F n) := by
  exact ⟨Taylor.shift D a F,Taylor.shift_zero D a F,Taylor.shift_eval D F a,
    Taylor.shift_slope D F a,Taylor.shift_first ha D F,fun _ => Taylor.shift_tail ha D F⟩

end LogRank.Vineyard
