module

public import LogRank.PeriodTest

/-! Matrix averages and stability of the contraction estimates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {A B I J G X Y : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  [Fintype G] [Fintype X] [Fintype Y] {p q k t n : ℕ}


def mean (S : Finset A) (F : A → Matrix J J ℝ) := (S.card:ℝ)⁻¹ • ∑ x ∈ S, F x

omit [Fintype A] [Fintype J] in
theorem mean_entry (S : Finset A) (F : A → Matrix J J ℝ) (i j : J) :
    mean S F i j = avg S (fun a => F a i j) := by
  simp [mean,avg,Matrix.sum_apply,div_eq_inv_mul]

omit [Fintype A] in
theorem mean_response (S : Finset A) (F : A → Matrix J J ℝ) (v : J → ℝ) :
    response (mean S F) v = avg S (fun a => response (F a) v) := by
  rw [mean,response,smul_mulVec,Matrix.sum_mulVec,dotProduct_smul,smul_eq_mul,dotProduct_sum,
    avg,div_eq_inv_mul]
  rfl

omit [Fintype A] in
theorem mean_scalar (S : Finset A) (F : A → Matrix J J ℝ) (u v : J → ℝ) :
    u ⬝ᵥ (mean S F *ᵥ v) = avg S (fun a => u ⬝ᵥ (F a *ᵥ v)) := by
  rw [mean,smul_mulVec,Matrix.sum_mulVec,dotProduct_smul,smul_eq_mul,dotProduct_sum,
    avg,div_eq_inv_mul]

omit [Fintype A] [Fintype J] in
theorem mean_symm (S : Finset A) (F : A → Matrix J J ℝ) (h : ∀ a, (F a)ᵀ = F a) :
    (mean S F)ᵀ = mean S F := by
  simp only [mean,transpose_smul,transpose_sum,h]

omit [Fintype A] in
theorem mean_short {S : Finset A} (hs : S.Nonempty) {F : A → Matrix J J ℝ}
    (hf : ∀ a ∈ S, Contractive (F a)) : Contractive (mean S F) := by
  intro v
  let u := mean S F *ᵥ v
  have hh : 2 * (u ⬝ᵥ u) ≤ u ⬝ᵥ u + v ⬝ᵥ v := by
    conv_lhs => rw [show u ⬝ᵥ u = avg S (fun a => u ⬝ᵥ (F a *ᵥ v))
      from mean_scalar S F u v,← avg_mul]
    apply avg_le hs
    intro a ha
    have he := en_nn (u - F a *ᵥ v)
    rw [en_sub] at he
    have hl := hf a ha v
    unfold en at he
    unfold test at hl
    linarith only [he,hl]
  change u ⬝ᵥ u ≤ _
  linarith only [hh]

theorem half_diff {M N : Matrix J J ℝ} (hm : Contractive M) (hn : Contractive N) :
    Contractive ((2:ℝ)⁻¹ • (M-N)) := by
  intro v
  rw [test,smul_mulVec,Matrix.sub_mulVec,dotProduct_smul,smul_dotProduct,smul_eq_mul,smul_eq_mul]
  have hh := en_tri (M *ᵥ v) 0 (N *ᵥ v)
  rw [sub_zero,zero_sub] at hh
  simp only [en,neg_dotProduct,dotProduct_neg,neg_neg] at hh
  have hu := hm v
  have hv := hn v
  unfold test at hu hv
  linarith only [hh,hu,hv]

end LogRank.Periods
