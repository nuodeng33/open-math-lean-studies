module

public import LogRank.CanopyCenterLayer
public import LogRank.CanopyCenterDescent

/-! A directional cap fits into a smaller ball after translating the center. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Canopy

open Finset Real Matrix Moment
open scoped Classical
variable {X H J : Type} [Fintype H] [Fintype J] {U V T : Finset X}
    {K : ℕ} {a b s R E : ℝ} {x : X → H → ℝ} {o : H → ℝ}


namespace Center

theorem move (hr : 0 < R) (ht : 1 ≤ s) {w v : H → ℝ} (hw : w ⬝ᵥ w = 1)
    (hv : R * ((v-o) ⬝ᵥ (v-o)) ≤ a) (hc : √(s/R) ≤ w ⬝ᵥ (v-o)) :
    R * ((v-(o+√(s/R) • w)) ⬝ᵥ (v-(o+√(s/R) • w))) ≤ a-s := by
  have hp := zero_lt_one.trans_le ht
  let t := √(s/R)
  have he : R*t^2 = s := by
    dsimp [t]
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hr.ne']
  have hm := mul_le_mul_of_nonneg_left hc
    (show 0 ≤ R*t by exact mul_nonneg hr.le (Real.sqrt_nonneg _))
  have hx (y : H → ℝ) (u : ℝ) :
      (y-u • w) ⬝ᵥ (y-u • w) = y ⬝ᵥ y - 2 * u * (w ⬝ᵥ y) + u^2 := by
    rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,
      smul_dotProduct,smul_dotProduct,dotProduct_smul,dotProduct_smul,hw,dotProduct_comm y w]
    simp only [smul_eq_mul]
    ring
  rw [← sub_sub,hx]
  unfold t at he hm
  linarith only [hv,he,hm]

theorem cap (hr : 0 < R) (hs : Still R E a U x)
    (hx : ∀ i ∈ U, R * ((x i-o) ⬝ᵥ (x i-o)) ≤ a)
    (wt : V ⊆ U) (w : H → ℝ) (hw : w ⬝ᵥ w = 1) (ht : 1 ≤ s) :
    (∑ i ∈ V, if √(s/R) ≤ w ⬝ᵥ (x i-o) then (1:ℝ) else 0) ≤ U.card * exp (-(E*s)) := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  apply hs s ht (o + √(s/R) • w) _ ((filter_subset _ _).trans wt)
  intro i hi
  obtain ⟨hv,hc⟩ := mem_filter.mp hi
  exact move hr ht hw (hx i (wt hv)) hc

theorem signs (hr : 0 < R) (s y : ℝ) :
    (if s ≤ R*y^2 then (1:ℝ) else 0) ≤
      (if √(s/R) ≤ y then (1:ℝ) else 0) + (if √(s/R) ≤ -y then (1:ℝ) else 0) := by
  split
  · rename_i h
    have hu := Real.sqrt_le_sqrt ((div_le_iff₀ hr).mpr
      (show s ≤ y^2*R by rwa [mul_comm]) : s/R ≤ y^2)
    rw [Real.sqrt_sq_eq_abs] at hu
    rcases le_total 0 y with hh|hh
    · rw [abs_of_nonneg hh] at hu
      rw [ite_eq_left hu]
      split <;> norm_num
    rw [abs_of_nonpos hh] at hu
    rw [ite_eq_left hu]
    split <;> norm_num
  split_ifs <;> norm_num

theorem directional (hr : 0 < R) (he : 1 ≤ E) (hs : Still R E a U x)
    (hx : ∀ i ∈ U, R * ((x i-o) ⬝ᵥ (x i-o)) ≤ a)
    (wt : V ⊆ U) (hc : (U.card:ℝ)*exp (-E) ≤ V.card)
    (w : H → ℝ) (hw : w ⬝ᵥ w = 1) :
    ∑ i ∈ V, R * (w ⬝ᵥ (x i-o))^2 ≤ 4 * (V.card:ℝ) := by
  refine layer_sum _ (b := a) ?_ ?_
  · intro i hi
    have h := Angle.cs w (x i-o)
    rw [hw,one_mul] at h
    exact (mul_le_mul_of_nonneg_left h hr.le).trans (hx i (wt hi))
  intro j
  have ht : 1 ≤ (j:ℝ)+2 := by linarith only [Nat.cast_nonneg (α := ℝ) j]
  have hn : (-w) ⬝ᵥ (-w) = 1 := by rw [neg_dotProduct,dotProduct_neg,neg_neg,hw]
  have hl := cap hr hs hx wt w hw ht
  have hh := cap hr hs hx wt (-w) hn ht
  simp only [neg_dotProduct] at hh
  have hg : exp (-(E*((j:ℝ)+2))) ≤ exp (-E)*exp (-((j:ℝ)+1)) := by
    rw [← exp_add]
    apply exp_le_exp.mpr
    nlinarith only [he,Nat.cast_nonneg (α := ℝ) j]
  have hd : (U.card:ℝ)*exp (-(E*((j:ℝ)+2))) ≤ V.card * exp (-((j:ℝ)+1)) := by
    apply (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc (exp_pos _).le
  apply (sum_le_sum (s := V) fun i _ => signs hr _ (w ⬝ᵥ (x i-o))).trans
  rw [sum_add_distrib]
  linarith only [hl,hh,hd]

end Center

end LogRank.Canopy
