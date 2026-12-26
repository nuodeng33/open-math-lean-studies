module

public import RA18.SparseIndexRay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A nearly maximal weighted Euclidean sum forces every pair
in its family to have a positive inner product. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Index
open Matrix Finset
variable {κ τ : Type} [Fintype κ] [Fintype τ] {g : ℝ}
  {v : κ → ℝ} {Y : Matrix κ τ ℝ} {X : τ → ℝ}

private theorem pair_bessel {a b X : τ → ℝ} (ha : sq a ≤ 1) (hb : sq b ≤ 1)
    (hp : 0 < a ⬝ᵥ X) (hq : 0 < b ⬝ᵥ X) (hl : a ⬝ᵥ b ≤ 0) :
    (a ⬝ᵥ X)^2 + (b ⬝ᵥ X)^2 ≤ sq X := by
  let s := a ⬝ᵥ X
  let t := b ⬝ᵥ X
  let y := s • a + t • b
  have hy : sq y ≤ s^2+t^2 := by
    rw [show y = _ from rfl,euclid_sum]
    have h₁ := mul_le_mul_of_nonneg_left ha (sq_nonneg s)
    have h₂ := mul_le_mul_of_nonneg_left hb (sq_nonneg t)
    have h₃ := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 2*s*t from (mul_pos (mul_pos (by norm_num) hp) hq).le) hl
    linarith only [h₁,h₂,h₃]
  have hh : y ⬝ᵥ X = s^2+t^2 := by
    unfold y s t
    rw [add_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
    ring
  have hc : (y ⬝ᵥ X)^2 ≤ sq y * sq X := sum_mul_sq_le_sq_mul_sq univ y X
  rw [hh,pow_two (s^2+t^2)] at hc
  exact le_of_mul_le_mul_left (hc.trans (mul_le_mul_of_nonneg_right hy (sq_nonnegative _)))
    (add_pos (sq_pos_of_ne_zero hp.ne') (sq_pos_of_ne_zero hq.ne'))

theorem acute (hg : 1 < g) (hx : 0 < sq X)
    (ht : (Fintype.card κ:ℝ)-1 < g^2*sq X)
    (hv : sq v = 1) (hn : ∀ j, 0 ≤ v j) (hy : ∀ j, sq (Y j) ≤ 1)
    (he : ∑ j, v j * (Y j ⬝ᵥ X) = g*sq X) :
    (∀ j, 0 < v j) ∧ (∀ j, 0 < Y j ⬝ᵥ X) ∧
      ∀ j k, j ≠ k → 0 < Y j ⬝ᵥ Y k := by
  classical
  let f := fun j => if 0 < v j ∧ 0 < Y j ⬝ᵥ X then Y j ⬝ᵥ X else 0
  have hsum : g*sq X ≤ v ⬝ᵥ f := by
    rw [← he]
    refine sum_le_sum fun j _ => ?_
    unfold f
    split
    · exact le_rfl
    next h =>
      rw [mul_zero]
      rcases (hn j).eq_or_lt with hz|hp
      · rw [← hz,zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos hp.le (le_of_not_gt (fun hq => h ⟨hp,hq⟩))
  have hb : ((Fintype.card κ:ℝ)-1) * sq X < sq f := by
    have hcs : (v ⬝ᵥ f)^2 ≤ sq v * sq f := sum_mul_sq_le_sq_mul_sq univ v f
    rw [hv,one_mul] at hcs
    have hh := (pow_le_pow_left₀ (mul_pos (zero_lt_one.trans hg) hx).le hsum 2).trans hcs
    rw [mul_pow,pow_two (sq X)] at hh
    exact (mul_lt_mul_of_pos_right ht hx).trans_le (by rwa [mul_assoc])
  have hnn (j) : 0 ≤ sq X - (f j)^2 := by
    rw [sub_nonneg]
    unfold f
    split
    · have hc : (Y j ⬝ᵥ X)^2 ≤ sq (Y j)*sq X :=
        sum_mul_sq_le_sq_mul_sq univ (Y j) X
      exact hc.trans (mul_le_of_le_one_left hx.le (hy j))
    simpa using hx.le
  have hd : ∑ j, (sq X - (f j)^2) < sq X := by
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    unfold sq at hb ⊢
    linarith only [hb]
  have hp (j) : 0 < v j ∧ 0 < Y j ⬝ᵥ X := by
    have hh := (single_le_sum (f := fun i => sq X-(f i)^2)
      (fun i _ => hnn i) (mem_univ j)).trans_lt hd
    by_contra hn
    simp [f,hn] at hh
  refine ⟨fun j => (hp j).1,fun j => (hp j).2,fun j k hjk => ?_⟩
  by_contra! hn
  have hh := pair_bessel (hy j) (hy k) (hp j).2 (hp k).2 hn
  have h₁ := (sum_le_sum_of_subset_of_nonneg (f := fun i => sq X-(f i)^2)
    (subset_univ ({j,k} : Finset κ)) (fun i _ _ => hnn i)).trans_lt hd
  simp only [sum_pair hjk,f,ite_eq_left (hp j),ite_eq_left (hp k)] at h₁
  linarith only [h₁,hh]

end RA18.Weight.Index
