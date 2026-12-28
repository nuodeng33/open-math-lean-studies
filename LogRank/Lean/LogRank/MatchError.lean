module

public import LogRank.MatchCount

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Match

open Equiv Finset Matrix

variable {g p b : ℕ} {H L J : Type} {I : Finset (Fin g)}
  {v : H → ℝ} {w : L → ℝ} {B E : Matrix H L ℝ}

def remainder (v : H → ℝ) (w : L → ℝ) (B E : Matrix H L ℝ)
    (I : Finset (Fin g)) (p : ℕ) : Tensor H L g :=
  fun z => ∑ S ∈ missed I p, sym (piece v w B E I S) z

def summand (v : H → ℝ) (w : L → ℝ) (E : Matrix H L ℝ)
    (I : Finset (Fin g)) (a : PairSet g) : Tensor H L g :=
  fun z => (-1 : ℝ)^(I \ a.1).card * sym (residual v w E (support I a)) z

theorem remainder_expansion (h : B = E + vecMulVec v w)
    (I : Finset (Fin g)) (p : ℕ) (z : Words H L g) :
    remainder v w B E I p z = ∑ a ∈ omitted I p, summand v w E I a z := by
  rw [remainder, omitted, sum_sigma]
  exact sum_congr rfl fun S hs => sym_bad h (missed_mem.mp hs).1 z

theorem sum_good_add_remainder (h : B = E + vecMulVec v w)
    (I : Finset (Fin g)) (p : ℕ) (z : Words H L g) :
    (∑ S ∈ tests I p, sym (piece v w B E I S) z) + remainder v w B E I p z =
      pure v w g z := by
  rw [remainder, tests, missed, sum_filter_add_sum_filter_not, sym_full h]

variable [Fintype H] [Fintype L] {S : ℝ}

theorem mass_summand (v : H → ℝ) (w : L → ℝ) (E : Matrix H L ℝ)
    (I : Finset (Fin g)) (a : PairSet g) :
    mass (summand v w E I a) = mass (sym (residual v w E (support I a))) := by
  have h : ∀ (t : ℝ) (n : ℕ), ((-1:ℝ)^n * t) * ((-1)^n * t) = t * t := by
    intro t n
    rw [mul_mul_mul_comm, ← mul_pow]
    simp
  simp only [mass, dotProduct, summand, h]

/-- A discarded matching has at least |I| minus p residual positions. -/
theorem remainder_mass_le (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1)
    (h : B = E + vecMulVec v w) (he : Eᵀ *ᵥ v = 0) (hf : E *ᵥ w = 0)
    (hE : Contract Eᵀ) (hS : mMass E ≤ S)
    (hb : 1 ≤ b) (hg : (b+1)*I.card ≤ g) (p : ℕ) :
    mass (remainder v w B E I p) ≤
      (18:ℝ)^I.card * ((b:ℝ)^(I.card-p))⁻¹ ^ 2 * Real.exp S := by
  let r := ((b:ℝ)^(I.card-p))⁻¹ ^ 2 * 2^I.card * Real.exp S
  have ht (a) (ha : a ∈ omitted I p) :
      mass (summand v w E I a) ≤ r := by
    rw [mass_summand]
    refine (sym_residual_le hv hw he hf hE hS (support I a)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (support_weight hb hg ha) (Real.exp_nonneg _)
  rw [funext (remainder_expansion h I p)]
  refine (mass_sum_le (omitted I p) (summand v w E I) ht).trans ?_
  calc
    _ ≤ ((3:ℝ)^I.card)^2 * r := by
      apply mul_le_mul_of_nonneg_right _ (by unfold r; positivity)
      have hc : ((omitted I p).card : ℝ) ≤ (3:ℝ)^I.card := by
        exact_mod_cast omitted_card_le I p
      gcongr
    _ = _ := by
      unfold r
      rw [show (18:ℝ) = 3^2 * 2 by norm_num, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 2]
      ring

theorem quarter_price {m p : ℕ} (hm : m = 2*p) (S : ℝ) :
    (18:ℝ)^m * ((72:ℝ)^(m-p))⁻¹ ^ 2 * Real.exp S = (1/4:ℝ)^m * Real.exp S := by
  rw [← inv_pow, ← pow_mul, show (m-p)*2=m by omega, ← mul_pow]
  norm_num

variable [Fintype J] {Q : Matrix J (H × L) ℝ} {c : J → ℝ}

theorem mass_diff (hq : ∀ a b, B a b = (Qᵀ *ᵥ c) (a,b)) (h : B = E + vecMulVec v w)
    (I : Finset (Fin g)) (p : ℕ) :
    mass ((detector Q I p)ᵀ *ᵥ witness c v w E I p - pure v w g) =
      mass (remainder v w B E I p) := by
  rw [mass, dotProduct, mass, dotProduct]
  refine sum_congr rfl fun z _ => ?_
  rw [Pi.sub_apply, synthesize hq v w E I p z, ← sum_good_add_remainder h I p z]
  ring

end LogRank.Match
