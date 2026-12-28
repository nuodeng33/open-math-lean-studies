module

public import LogRank.XorRank

/-! Integer expansions with a common dyadic denominator.
Use the dual formulation so that coordinate splitting is exact. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Walsh

open Finset Matrix Paths Charts
variable {n d m k r : ℕ} {h : Bits n → Bool} {c : Bits n → ℤ}

def Gran (h : Bits n → Bool) (d : ℕ) :=
  ∃ c : Bits n → ℤ, W (liftZ c) = ((2:ℝ)^d) • values h

theorem spectrum {u v : Bits n → ℝ} (hd : W u = ((2:ℝ)^d) • v) :
    ((2:ℝ)^d) • W v = ((2:ℝ)^n) • u := by
  rw [← scale,← hd,invert]

theorem integer_char (x y : Bits n) : ∃ a : ℤ, character x y = a := by
  have ha : |character x y| = 1 := walsh_unit x y
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp ha with ha|ha
  · exact ⟨1,by simpa⟩
  exact ⟨-1,by simpa⟩

theorem full (h : Bits n → Bool) : Gran h n := by
  choose z hz using (integer_char (n := n))
  let c (x : Bits n) : ℤ := ∑ y, if h y then z x y else 0
  have he : liftZ c = W (values h) := by
    funext x
    simp only [expand,liftZ,c,Int.cast_sum]
    refine sum_congr rfl fun y _ => ?_
    cases hy : h y <;> simp [hz,values,hy]
  exact ⟨c,by rw [he,invert]⟩

theorem lower (hd : W (liftZ c) = ((2:ℝ)^(d+1)) • values h)
    (he : ∀ x, (2:ℤ) ∣ c x) : Gran h d := by
  choose b hb using he
  have hu : liftZ c = (2:ℝ) • liftZ b := by
    funext x
    simp [liftZ,hb]
  rw [hu,scale,pow_succ',mul_smul] at hd
  exact ⟨b,smul_right_injective _ (show (2:ℝ) ≠ 0 by norm_num) hd⟩

theorem support_eq (hd : W (liftZ c) = ((2:ℝ)^d) • values h) :
    support (liftZ c) = support (W (values h)) := by
  ext x
  have ht := congrFun (spectrum hd) x
  simp only [Pi.smul_apply,smul_eq_mul] at ht
  simp only [support,mem_filter,mem_univ,true_and]
  rw [← mul_ne_zero_iff_left (show (2:ℝ)^n ≠ 0 by positivity),← ht,
    mul_ne_zero_iff_left (show (2:ℝ)^d ≠ 0 by positivity)]

end LogRank.Walsh
