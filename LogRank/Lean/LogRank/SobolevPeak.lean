module

public import LogRank.SobolevSum
public import LogRank.DoubleWeight
public import LogRank.DoubleMarkStrongPeak

/-! Control the maximum renormalized energy using the measured output. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Sobolev

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {Z : Type} [Fintype Z] {d k h s N : ℕ}
    {f v : Coef Z d} {t η X b ξ ρ : ℝ} {G H P B : Op Z d}

open DoubleMark (allowance)
open DoubleMark.Strong (young_sub)

theorem caps_peak (v f : Coef Z d) (k N : ℕ) (hρ : 0 < ρ) :
    ∃ X : ℝ, 0 ≤ X ∧ Caps v f k N ρ X ∧
      ∃ j ≤ N, energy (pace d) (probeAt v j) f k d = ρ^j * X := by
  let W := fun j => energy (pace d) (probeAt v j) f k d / ρ^j
  obtain ⟨j,hj,hmax⟩ := exists_max_image (range (N+1)) W (by simp)
  refine ⟨W j,div_nonneg (sqMean_nn _) (pow_pos hρ _).le,?_,j,Nat.le_of_lt_succ
    (mem_range.mp hj),?_⟩
  · intro m hm
    rw [mul_comm,← div_le_iff₀ (pow_pos hρ m)]
    exact hmax m (mem_range.mpr (Nat.lt_succ_of_le hm))
  unfold W
  rw [mul_div_cancel₀ _ (pow_pos hρ j).ne']

private theorem numeric {F G T X ξ a t : ℝ}
    (hu : 8*F ≤ (8+1)*T + 8*(8+1)*G) (hq : F = t*X)
    (hc : 5*T ≤ 4*(t*X)) (hm : G ≤ a*(t*ξ)) :
    t*X ≤ t*(90*a*ξ) := by
  linarith only [hu,hq,hc,hm]

theorem peak_estimate (hk : k+k = d) (hdeg : DegreeLE f k) (hv : central v)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 252)
    (he : 0 < ξ) (hn : energy (pace d) (down Z d) f k d ≤ ρ^N * ξ)
    (hw : ∀ j, sqMean d (output (pace d) (probeAt v j) f k) ≤ allowance d * (ρ^j * ξ))
    (hx : Caps v f k N ρ X) (hX : 0 ≤ X) (j : ℕ) (hj : j ≤ N)
    (hj' : energy (pace d) (probeAt v j) f k d = ρ^j * X) :
    X ≤ 90 * allowance d * ξ := by
  have hb : 1 ≤ allowance d :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (fac_one _))
  rcases le_total X ξ with hs|hs
  · linarith only [hs,he,mul_le_mul_of_nonneg_right hb he.le]
  have hN := hn.trans (mul_le_mul_of_nonneg_left hs (pow_pos hρ N).le)
  let F := coupon (pace d) 1 (probeAt v j) f k 0
  let G := output (pace d) (probeAt v j) f k
  let T := fun g => ∑ h ∈ range k, coupon (pace d) 1 (probeAt v j) f k (h+1) g
  have heq : F = G-T := by
    funext g
    rw [Pi.sub_apply,eq_sub_iff_add_eq]
    unfold F G T
    rw [coupon_sum _ _ (genuine v j).empty hdeg hk.le,sum_range_succ',add_comm]
  have hq : sqMean d F = ρ^j * X := by
    unfold F
    rw [coupon_base]
    exact hj'
  have hc : 5 * sqMean d T ≤ 4*(ρ^j * X) := tails_le hk hρ hρ' hv hx hX hN j hj
  have hm : sqMean d G ≤ allowance d * (ρ^j * ξ) := hw j
  have hu := young_sub (N := d) (by norm_num : (0:ℝ) ≤ 8) G T
  rw [← heq] at hu
  apply le_of_mul_le_mul_left _ (pow_pos hρ j)
  exact numeric hu hq hc hm

theorem window (f : Coef Z d) (k : ℕ) (hρ : 1 < ρ) (he : 0 < ξ) :
    ∃ N, 1 ≤ ρ^N * ξ ∧ energy (pace d) (down Z d) f k d ≤ ρ^N * ξ := by
  let E := energy (pace d) (down Z d) f k d
  have hE : 0 ≤ E := sqMean_nn _
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt ((1+E)/ξ) hρ
  have ha : 1+E ≤ ρ^N * ξ :=
    ((div_lt_iff₀ he).mp hN).le
  exact ⟨N,(le_add_of_nonneg_right hE).trans ha,(le_add_of_nonneg_left zero_le_one).trans ha⟩

end LogRank.Square.Fast.Sobolev
