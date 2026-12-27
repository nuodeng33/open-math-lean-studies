module

public import RA18.MixTilt
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! A weakly failing direction at an active selection has zero first variation. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Mixture
open Matrix Finset Decoder Filter Topology
open scoped Classical
variable {n r : ℕ} {V : Frame n r} {w : Fin n → ℝ} {i : Fin n} {F : Table n r}


variable {x : Fin n → ℝ} {J : Choice n r}

theorem step_error (V : Frame n r) (w : Fin n → ℝ) (i : Fin n)
    (x : Fin n → ℝ) (s : ℝ) :
    error V w (step i x s) = error V w x +
      2 * s * x i * ((V *ᵥ (Vᵀ *ᵥ x)) i - w i * x i) +
      s^2 * x i ^ 2 * (sq (Vᵀ *ᵥ Pi.single i 1) - w i) := by
  let u := Vᵀ *ᵥ x
  let v := Vᵀ *ᵥ Pi.single i 1
  have hv : v ⬝ᵥ u = (V *ᵥ (Vᵀ *ᵥ x)) i := by
    change (Vᵀ *ᵥ Pi.single i 1) ⬝ᵥ u = (V *ᵥ u) i
    rw [mulVec_transpose,← dotProduct_mulVec,single_dotProduct,one_mul]
  rw [error,error,step_bill,step,mulVec_add,mulVec_smul]
  change sq (u + _ • v) - _ = sq u - _ + _ + s^2 * x i ^ 2 * (sq v - w i)
  rw [sq_dot,sq_dot,sq_dot,add_dotProduct,dotProduct_add,dotProduct_add,
    smul_dotProduct,dotProduct_smul,smul_dotProduct,dotProduct_smul,
    dotProduct_comm u v,hv]
  simp only [smul_eq_mul]
  ring

theorem stationary (hv : Vᵀ * V = 1) (hs : ∀ j ∉ J.val, x j = 0)
    (he : error V w x = 0) (hz : Decoder.principal V J.val w)
    (hi : x i ≠ 0) : (V *ᵥ (Vᵀ *ᵥ x)) i = w i * x i := by
  have hh : ∑ i, w i * x i ^ 2 = sq (V *ᵥ (Vᵀ *ᵥ x)) :=
    (sub_eq_zero.mp he).symm.trans (isometry_sq hv _).symm
  have ha : i ∈ J.val := Classical.byContradiction fun h => hi (hs i h)
  refine (Decoder.equality ((allows_principal hv).mpr hz) hs ?_ hh ha).symm
  intro y
  change (x - V *ᵥ (Vᵀ *ᵥ x)) ⬝ᵥ (V *ᵥ y) = _
  rw [dotProduct_mulVec,← mulVec_transpose,mulVec_sub,mulVec_mulVec,hv,one_mulVec,
    sub_self,zero_dotProduct]

theorem room (h : w i < sq (Vᵀ *ᵥ Pi.single i 1))
    (he : error V w x ≤ 0) (hi : x i ≠ 0) :
    x i ^ 2 < sq x := by
  by_contra! hn
  have hx : x = x i • Pi.single i (1:ℝ) := by
    funext j
    by_cases hj : j = i
    · subst j; simp
    have hh := single_le_sum (s := (univ : Finset (Fin n)).erase i)
      (f := fun k => x k ^ 2) (fun k _ => sq_nonneg _) (mem_erase.mpr ⟨hj,mem_univ _⟩)
    have hq := sum_erase_add (f := fun k => x k ^ 2) univ (mem_univ i)
    have hz : x j = 0 := by unfold sq at hn; nlinarith only [hn,hh,hq]
    simp [hj,hz]
  have hb : bill w x = w i * x i ^ 2 := by
    refine sum_eq_single i ?_ (by simp)
    intro j _ hj
    have hk := congrFun hx j
    simp [hj] at hk
    rw [hk];ring
  have hs := sub_nonpos.mp he
  rw [hb] at hs
  conv_lhs at hs => rw [hx,mulVec_smul]
  simp only [sq,Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum] at hs
  exact h.not_ge (le_of_mul_le_mul_left (hs.trans_eq (mul_comm _ _)) (sq_pos_of_ne_zero hi))

end RA18.Weight.Mixture
