module

public import LogRank.QuadraticLayers

/-! Bound the cost of the two kinds of generators separately. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Weighted

open BinaryGrowth ProductGrowth
variable {X : Type} [Fintype X] {z : ℝ} {a b c : ℕ → ℕ}

theorem split_two (hz : 0 ≤ z) (h₀ : c 0 = a 0) (h₁ : c 1 = a 1)
    (hs : ∀ j, c (j+2) ≤ a (j+2) + b j) (k : ℕ) :
    value z c (k+2) ≤ value z a (k+2) + z^2 * value z b k := by
  rw [offset,offset z a,h₀]
  have ht := split_le (c := fun j => c (j+1)) (a := fun j => a (j+1)) hz h₁.le hs k
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht hz)).trans_eq (by ring)

omit [Fintype X] in
theorem tail (z : ℝ) (E L : Space X) (k : ℕ) :
    value z (layer E L) (k+1) = dim L + z * value z (layer E ((1 ⊔ E)*L)) k := by
  rw [offset,show layer E L 0 = dim L by simp [layer]]
  have ht : (fun i => layer E L (i+1)) = layer E ((1 ⊔ E)*L) := by
    funext i
    simp only [layer,pow_succ,mul_assoc]
  rw [ht]

theorem reduce (P E L : Space X) (hz : 0 ≤ z) (h : z < 1) (k : ℕ) :
    value z (cost P E L) k ≤ rate z ^ (dim P+1)*value (z^2) (layer E L) k := by
  have hp := pow_nonneg (rate_pos h).le (dim P+1)
  induction k using Nat.twoStepInduction generalizing L with
  | zero =>
    rw [value,value,cost_zero,show layer E L 0 = dim L by simp [layer]]
    exact linear P L hz h 0
  | one =>
    have he : value z (cost P E L) 1 = value z (layer P L) 1 := by
      simp only [value,zero_add,cost_zero,cost_one]
    rw [he]
    exact (linear P L hz h 1).trans (mul_le_mul_of_nonneg_left
      (by simpa [value,layer] using inc (sq_nonneg z) (layer E L) 0) hp)
  | more k ih _ =>
    have hh := split_two hz (cost_zero P E L) (cost_one P E L) (cost_step P E L) k
    refine hh.trans ((add_le_add (linear P L hz h _)
      (mul_le_mul_of_nonneg_left (ih _) (sq_nonneg z))).trans ?_)
    apply le_trans _ (mul_le_mul_of_nonneg_left (inc (sq_nonneg z) (layer E L) (k+1)) hp)
    rw [tail]
    exact le_of_eq (by ring)

theorem bound (P E L : Space X) (hz : 0 ≤ z) (h : z < 1) (k : ℕ) :
    value z (cost P E L) k ≤ rate z^(dim P+1) * (rate (z^2)^(dim E+1)*dim L) := by
  have he : z^2 < 1 := by nlinarith
  exact (reduce P E L hz h k).trans (mul_le_mul_of_nonneg_left (linear E L
    (sq_nonneg z) he k) (pow_nonneg (rate_pos h).le _))

end LogRank.Weighted
