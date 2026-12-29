module

public import LogRank.ErasureForce

/-! A tilted count of the shatterer avoids paying a logarithm of the number of probes per unit of dimension. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Erasure

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Greedy
variable {z a s j : ℕ} {f : X → Y → Bool}

variable [Fintype Y] {E : Matrix X Y ℝ}

theorem Small.tilted (h : Small f E d) (l : Fin m ↪ X) {t : ℝ} (ht : 0 < t)
    (hu : t ≤ 1) : ((patterns f E l).card:ℝ)*t^d ≤ (1+t)^m := by
  let F := patterns f E l
  have ha : F.card ≤ F.shatterer.card := card_le_card_shatterer F
  have he (B : Finset (Fin m)) (hB : B ∈ F.shatterer) : t^d ≤ t^B.card :=
    pow_le_pow_of_le_one ht.le hu (h (shatter (mem_shatterer.mp hB)).some)
  calc
    _ ≤ (F.shatterer.card:ℝ)*t^d := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) (by positivity)
    _ = ∑ _ ∈ F.shatterer, t^d := by simp
    _ ≤ ∑ B ∈ F.shatterer, t^B.card := sum_le_sum he
    _ ≤ ∑ B : Finset (Fin m), t^B.card := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by
      intro i _ _; positivity)
    _ = _ := by simpa [add_comm t] using Fintype.sum_pow_mul_eq_add_pow (Fin m) t 1

theorem Small.exponential (h : Small f E d) (l : Fin m ↪ X) {t : ℝ} (ht : 0 < t)
    (hu : t ≤ 1) :
    ((patterns f E l).card:ℝ) ≤ Real.exp (m*Real.log (1+t)-d*Real.log t) := by
  rw [Real.exp_sub,Real.exp_natCast_mul,Real.exp_natCast_mul,Real.exp_log (by positivity),
    Real.exp_log ht,le_div_iff₀ (by positivity)]
  exact h.tilted l ht hu

end LogRank.Erasure
