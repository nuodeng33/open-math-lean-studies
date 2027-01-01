module

public import LogRank.CanopyCenterCap

/-! Uniform bounds on unnormalized directions and rectangular test matrices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Canopy

open Finset Real Matrix Moment
open scoped Classical
variable {X H J : Type} [Fintype H] [Fintype J] {U V T : Finset X}
    {K : ℕ} {a b s R E : ℝ} {x : X → H → ℝ} {o : H → ℝ}


namespace Center

theorem row_bound (hr : 0 < R) (he : 1 ≤ E) (hs : Still R E a U x)
    (hx : ∀ i ∈ U, R * ((x i-o) ⬝ᵥ (x i-o)) ≤ a)
    (wt : V ⊆ U) (hc : (U.card:ℝ)*exp (-E) ≤ V.card) (w : H → ℝ) :
    ∑ i ∈ V, R * (w ⬝ᵥ (x i-o))^2 ≤ (w ⬝ᵥ w) * (4 * (V.card:ℝ)) := by
  rcases (Angle.nn w).eq_or_lt with hw|hw
  · rw [← hw,zero_mul]
    apply sum_nonpos
    intro i _
    have hg := Angle.cs w (x i-o)
    rw [← hw,zero_mul] at hg
    exact mul_nonpos_of_nonneg_of_nonpos hr.le hg
  let t := √(w ⬝ᵥ w)
  have ht : 0 < t := Real.sqrt_pos.mpr hw
  have ht' : t^2 = w ⬝ᵥ w := Real.sq_sqrt hw.le
  have hu : (t⁻¹ • w) ⬝ᵥ (t⁻¹ • w) = 1 := by
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← ht']
    field_simp
  have hh := directional hr he hs hx wt hc _ hu
  apply le_trans _ (mul_le_mul_of_nonneg_left hh hw.le)
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => le_of_eq ?_
  rw [smul_dotProduct,smul_eq_mul,← ht']
  field_simp

theorem matrix_bound (hr : 0 < R) (he : 1 ≤ E) (hs : Still R E a U x)
    (hx : ∀ i ∈ U, R * ((x i-o) ⬝ᵥ (x i-o)) ≤ a)
    (wt : V ⊆ U) (hc : (U.card:ℝ)*exp (-E) ≤ V.card) (A : Matrix J H ℝ) :
    ∑ i ∈ V, R * test A (x i-o) ≤ Angle.mass A * (4 * (V.card:ℝ)) := by
  have hh := sum_le_sum (s := (univ : Finset J)) fun j _ =>
    row_bound hr he hs hx wt hc (A j)
  rw [sum_comm,← Finset.sum_mul] at hh
  have ha : Angle.mass A = ∑ j, A j ⬝ᵥ A j := by
    simp only [Angle.mass_sum,dotProduct,sq]
  rw [ha]
  apply le_trans _ hh
  refine sum_le_sum fun i _ => le_of_eq ?_
  simp only [test,mulVec,dotProduct,sq,Finset.mul_sum]

theorem thin (hr : 0 < R) (hk : 1 ≤ K) (hu : U.Nonempty)
    (hs : Still R ((K:ℝ)^200000) a U x) (ha : a ≤ R)
    (hx : ∀ i ∈ U, R * ((x i-o) ⬝ᵥ (x i-o)) ≤ a) :
    ThinCloud K R U (fun i => x i-o) := by
  have hp : 0 < K := hk
  have he : 1 ≤ (K:ℝ)^200000 := one_le_pow₀ (by exact_mod_cast hk)
  refine ⟨hu,fun i hi => le_of_mul_le_mul_left (by rw [mul_one];exact (hx i hi).trans ha) hr,?_⟩
  intro I _ A _ hm
  let W := U.filter fun i => 4/(K:ℝ)^4000 < test A (x i-o)
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  change (W.card:ℝ) ≤ _
  by_contra! h
  have hw : W.Nonempty := card_pos.mp (by
    exact_mod_cast lt_trans (mul_pos (card_real hu) (exp_pos _)) h)
  have hb := matrix_bound hr he hs hx (filter_subset _ _) h.le A
  have hl : (∑ _i ∈ W, R * (4/(K:ℝ)^4000)) < ∑ i ∈ W, R * test A (x i-o) := by
    apply sum_lt_sum_of_nonempty hw
    intro i hi
    exact mul_lt_mul_of_pos_left (mem_filter.mp hi).2 hr
  rw [sum_const,nsmul_eq_mul] at hl
  apply hl.not_ge
  exact hb.trans ((mul_le_mul_of_nonneg_right hm (by positivity)).trans_eq (by ring))

end Center

end LogRank.Canopy
