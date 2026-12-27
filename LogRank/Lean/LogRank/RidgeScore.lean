module

public import LogRank.RidgeGram
import Mathlib.Algebra.Order.Ring.Pow

/-! A rational test for closeness to a linear space.
The degree controls the separation between acceptance and rejection.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Ridge
open Matrix Finset
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] {R ε : ℝ} {m k : ℕ}

def score (B : Matrix I J ℝ) (u : I → ℝ) (R : ℝ) (m : ℕ) : ℝ :=
  (1 - loss B u / R)^m

theorem score_bounds (B : Matrix I J ℝ) (u : I → ℝ) (hR : 0 < R)
    (hu : u ⬝ᵥ u ≤ R) (m : ℕ) :
    0 ≤ score B u R m ∧ score B u R m ≤ 1 := by
  have hl : 0 ≤ 1-loss B u/R :=
    sub_nonneg.mpr ((div_le_one hR).mpr ((loss_le B u).trans hu))
  exact ⟨pow_nonneg hl _,pow_le_one₀ hl (sub_le_self _ (div_nonneg (loss_nonneg _ _) hR.le))⟩

theorem accept (B : Matrix I J ℝ) (u : I → ℝ) (hR : 0 < R)
    (hu : u ⬝ᵥ u ≤ R) (hl : 2*(m:ℝ)*loss B u ≤ R) :
    1/2 ≤ score B u R m := by
  have hh : loss B u/R ≤ 1 := (div_le_one hR).mpr ((loss_le B u).trans hu)
  have hm : (m:ℝ)*(loss B u/R) ≤ 1/2 := by
    rw [← mul_div_assoc,div_le_iff₀ hR]
    linarith
  unfold score
  rw [sub_eq_add_neg]
  exact le_trans (by linarith : (1:ℝ)/2 ≤ 1 + (m:ℝ)*(-(loss B u/R)))
    (one_add_mul_le_pow (by linarith) _)

theorem reject (B : Matrix I J ℝ) (u : I → ℝ) (hR : 0 < R)
    (hu : u ⬝ᵥ u ≤ R) (hl : (k:ℝ)*R ≤ (m:ℝ)*loss B u) :
    score B u R m ≤ 1/(2:ℝ)^k := by
  have hx : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hm : (k:ℝ) ≤ (m:ℝ)*(loss B u / R) := by
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hR).mpr hl
  have hh : loss B u/R ≤ 1 := (div_le_one hR).mpr ((loss_le B u).trans hu)
  calc
    _ ≤ (Real.exp (-(loss B u/R)))^m := by
      apply pow_le_pow_left₀ (sub_nonneg.mpr hh)
      linarith [Real.add_one_le_exp (-(loss B u/R))]
    _ ≤ Real.exp (-(k:ℝ)) := by
      rw [← Real.exp_natCast_mul,mul_neg]
      exact Real.exp_monotone (neg_le_neg hm)
    _ ≤ _ := by
      rw [Real.exp_neg,one_div]
      apply inv_anti₀ (by positivity)
      convert pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 2) hx k using 1
      rw [← Real.exp_natCast_mul,mul_one]

/-- One scale suffices for all finitely many exact hits, even without
a bound on any of their coefficient vectors. -/
theorem common_scale {Z : Type} [Fintype Z] (B : Z → Matrix I J ℝ)
    (u : Z → I → ℝ) (v : Z → J → ℝ) (hR : 1 ≤ R) (hu : ∀ z, u z ⬝ᵥ u z ≤ R)
    (he : ∀ z, B z *ᵥ v z = u z) (m : ℕ) :
    ∃ t : ℝ, 0 < t ∧ ∀ z, 1/2 ≤ score (t • B z) (u z) R m := by
  let a (z : Z) := 2*(m:ℝ)*(v z ⬝ᵥ v z)
  have ha (z : Z) : 0 ≤ a z :=
    mul_nonneg (by positivity) (self_nonneg _)
  let t := 1 + ∑ z, a z
  have ht : 1 ≤ t := le_add_of_nonneg_right (sum_nonneg fun z _ => ha z)
  have ht' : 0 < t := zero_lt_one.trans_le ht
  refine ⟨t,ht',fun z => accept _ _ (zero_lt_one.trans_le hR) (hu z) ?_⟩
  have hh : (t • B z) *ᵥ (t⁻¹ • v z) = u z := by
    rw [smul_mulVec,mulVec_smul,smul_inv_smul₀ ht'.ne',he]
  have hp : a z ≤ t*t :=
    (single_le_sum (f := a) (fun i _ => ha i) (mem_univ z)).trans
      ((le_add_of_nonneg_left zero_le_one).trans (le_mul_of_one_le_right ht'.le ht))
  apply le_trans (mul_le_mul_of_nonneg_left (loss_le_coeff _ _ _ hh) (by positivity))
  apply le_trans _ hR
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  rw [show 2*(m:ℝ)*(t⁻¹*(t⁻¹*(v z ⬝ᵥ v z))) = a z/(t*t) by
    unfold a; rw [div_eq_mul_inv,mul_inv]; ring]
  exact (div_le_one (by positivity)).mpr hp

/-- The sup norm error can be tested without a bound on the scale t. -/
theorem fit_of_score (B : Matrix I J ℝ) (u : I → ℝ) (hR : 0 < R)
    (hu : u ⬝ᵥ u ≤ R) (he : 0 < ε)
    (hm : (k:ℝ)*R ≤ (m:ℝ)*ε^2) (hs : 1/(2:ℝ)^k < score B u R m) :
    ∃ v : J → ℝ, ∀ i, |u i - (B *ᵥ v) i| < ε := by
  have hl : loss B u < ε^2 := by
    by_contra! h
    exact hs.not_ge (reject _ _ hR hu
      (hm.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))))
  obtain ⟨v,hv⟩ := recover B u
  refine ⟨v,fun i => ?_⟩
  have h := (hv i).trans_lt hl
  rw [← sq_abs] at h
  exact lt_of_pow_lt_pow_left₀ 2 he.le h

end LogRank.Ridge
