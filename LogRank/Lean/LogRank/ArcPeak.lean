module

public import LogRank.ArcTail

/-! The last level is a full matrix and the peak lies inside the controlled window. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {Z : Type} [Fintype Z] {d k h s n m j N : ℕ}
    {f v : Coef Z d} {t r δ η X A ρ : ℝ} {L u ξ : ℝ} {P : Op Z d}

def quota (d : ℕ) := (2:ℝ)^(21*d)*(d.factorial:ℝ)^3
open DoubleMark.Strong (young_sub)

theorem caps_peak (v f : Coef Z d) (r : ℝ) (k N : ℕ) (hρ : 0 < ρ) :
    ∃ X : ℝ, 0 ≤ X ∧ Cap v f r k N ρ X ∧
      ∃ j ≤ N+1, energy r (viewAt v N j) f k d = ρ^j * X := by
  let W := fun j => energy r (viewAt v N j) f k d / ρ^j
  obtain ⟨j,hj,hmax⟩ := exists_max_image (range (N+1+1)) W (by simp)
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

theorem peak_estimate (hr : 0 < r) (hbig : Large d r)
    (hk : k+k = d) (hdeg : DegreeLE f k) (hv : central v)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 252)
    (he : 0 < ξ) (hn : energy r (viewAt v N (N+1)) f k d ≤ ρ^(N+1) * ξ)
    (hw : ∀ j ≤ N, sqMean d (output r (viewAt v N j) f k) ≤ quota d * (ρ^j * ξ))
    (hx : Cap v f r k N ρ X) (hX : 0 ≤ X) (j : ℕ) (hj : j ≤ N+1)
    (hj' : energy r (viewAt v N j) f k d = ρ^j * X) :
    X ≤ 90 * quota d * ξ := by
  have hb : 1 ≤ quota d :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (fac_one _))
  rcases le_or_gt X ξ with hs|hs
  · linarith only [hs,he,mul_le_mul_of_nonneg_right hb he.le]
  have hj : j ≤ N := by
    by_contra! hj
    have hj'₀ : j = N+1 := by omega
    subst j
    rw [hj'] at hn
    exact (not_le.mpr hs) (le_of_mul_le_mul_left hn (pow_pos hρ _))
  let F := coupon r 1 (viewAt v N j) f k 0
  let G := output r (viewAt v N j) f k
  let T := fun g => ∑ h ∈ range k, coupon r 1 (viewAt v N j) f k (h+1) g
  have heq : F = G-T := by
    funext g
    rw [Pi.sub_apply,eq_sub_iff_add_eq]
    unfold F G T viewAt
    rw [coupon_sum _ _ (read_bent_zero _ _) hdeg hk.le,sum_range_succ',add_comm]
  have hq : sqMean d F = ρ^j * X := by
    unfold F
    rw [coupon_base]
    exact hj'
  have hc : 5 * sqMean d T ≤ 4*(ρ^j * X) := all_terms hdeg hr hbig hk hρ hρ' hv hx hX j hj
  have hm : sqMean d G ≤ quota d * (ρ^j * ξ) := hw j hj
  have hu := young_sub (N := d) (by norm_num : (0:ℝ) ≤ 8) G T
  rw [← heq] at hu
  apply le_of_mul_le_mul_left _ (pow_pos hρ j)
  exact numeric hu hq hc hm

theorem window (v f : Coef Z d) (r : ℝ) (k : ℕ) (hρ : 1 < ρ) (he : 0 < ξ) :
    ∃ N, 1 ≤ ρ^N * ξ ∧ energy r (viewAt v N (N+1)) f k d ≤ ρ^(N+1) * ξ := by
  let E := energy r (bent (bridgeMix (1 : Op Z d)) * 1) f k d
  have hE : 0 ≤ E := sqMean_nn _
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt ((1+E)/ξ) hρ
  have ha : 1+E ≤ ρ^N * ξ :=
    ((div_lt_iff₀ he).mp hN).le
  refine ⟨N,(le_add_of_nonneg_right hE).trans ha,?_⟩
  rw [viewAt,bandMix,G_end v (by omega : N < N+1)]
  exact ((le_add_of_nonneg_left zero_le_one).trans ha).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hρ.le (Nat.le_succ N)) he.le)

end LogRank.Square.Fast.Arc
