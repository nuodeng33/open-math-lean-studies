module

public import LogRank.CanopyCenterMatrix

/-! Extract a thin translated cloud without paying for the ambient dimension. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Canopy

open Finset Real Matrix Moment
open scoped Classical
variable {X H J : Type} [Fintype H] [Fintype J] {U V T : Finset X}
    {K : ℕ} {a b s R E : ℝ} {x : X → H → ℝ} {o : H → ℝ}


theorem center (hk : 1 ≤ K) (hr : 0 < R) (ht : T.Nonempty)
    (hx : ∀ i ∈ T, x i ⬝ᵥ x i ≤ 1) :
    ∃ U ⊆ T, ∃ o : H → ℝ, o ⬝ᵥ o ≤ 4 ∧
      log ((T.card:ℝ) / U.card) ≤ R*(K:ℝ)^200000 ∧
      ThinCloud K R U (fun i => x i-o) := by
  have h₀ (i : X) (hi : i ∈ T) : R * ((x i-0) ⬝ᵥ (x i-0)) ≤ R := by
    rw [sub_zero]
    exact mul_le_of_le_one_right hr.le (hx i hi)
  obtain ⟨n,hn⟩ := exists_nat_gt R
  obtain ⟨U,hu,p,b,hw,hb,hl,hg,hs,hc⟩ :=
    Center.descend hr ht ((K:ℝ)^200000) n hn.le h₀
  have h := Center.thin hr hk hw hs hl hg
  refine ⟨U,hu,p,?_,?_,h⟩
  · obtain ⟨i,hi⟩ := hw
    have ho := h.unit i hi
    have hf := Angle.nn (x i + (x i - p))
    let y := x i-p
    have hy : y ⬝ᵥ y ≤ 1 := ho
    have he (u v : H → ℝ) :
        (u-v) ⬝ᵥ (u-v) + (u+v) ⬝ᵥ (u+v) = 2 * (u ⬝ᵥ u + v ⬝ᵥ v) := by
      simp only [add_dotProduct,dotProduct_add,sub_dotProduct,dotProduct_sub]
      ring
    have he' := he (x i) y
    rw [show x i - y = p by dsimp [y]; abel] at he'
    change 0 ≤ (x i + y) ⬝ᵥ (x i + y) at hf
    linarith only [he',hy,hf,hx i (hu hi)]
  · apply (Real.log_le_iff_le_exp (div_pos (card_real ht) (card_real hw))).mpr
    rw [div_le_iff₀ (card_real hw),mul_comm _ (U.card:ℝ)]
    apply hc.trans
    apply mul_le_mul_of_nonneg_left _ (card_real hw).le
    rw [mul_comm R]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_self R hb) (by positivity))

theorem center_half (hk : 1 ≤ K) (hr : 0 < R) (ht : T.Nonempty)
    (hx : ∀ i ∈ T, x i ⬝ᵥ x i ≤ 1) :
    ∃ U ⊆ T, ∃ o : H → ℝ, o ⬝ᵥ o ≤ 4 ∧
      log ((T.card:ℝ) / U.card) ≤ R*(K:ℝ)^200000 ∧
      ThinCloud K R U (fun i => (1/2:ℝ) • (x i-o)) := by
  obtain ⟨U,hu,p,hp,hc,h⟩ := center hk hr ht hx
  refine ⟨U,hu,p,hp,hc,h.nonempty,?_,?_⟩
  · intro i hi
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    have hh : (x i-p) ⬝ᵥ (x i-p) ≤ 1 := h.unit i hi
    linarith only [hh]
  intro I _ A ha hm
  apply le_trans _ (h.tail A ha hm)
  refine sum_le_sum fun i _ => ?_
  rw [test_mul]
  split
  · rename_i ht'
    have he : 4 / (K:ℝ)^4000 < test A (x i - p) := by
      linarith only [ht',test_nonneg A (x i-p)]
    rw [ite_eq_left he]
  split <;> norm_num

end LogRank.Canopy
