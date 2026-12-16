import MAISO4TrialIntegral
import MAISO4Envelope

/-! # The explicit centered four-column trial, its exact dense risk,
and its uniform sparse upper bound. -/
open MeasureTheory Set
open scoped BigOperators Classical Topology
namespace MAIS.O4.Rank
noncomputable section

open SparseUniform O4FirstCap
variable {n m : ℕ} {S c : ℝ}



def trial (x : X 4) := ∑ i, (x i - relu (simplexPrediction (n := 3) 0 i x))^2

theorem trial_cont : Continuous trial := by unfold trial simplexPrediction relu; fun_prop

theorem trial_integral (hS : 0 ≤ S) (hu : S ≤ 1) :
    (∫ x, trial x ∂inputLaw 4 S) =
      ∑ i, ∫ x, (x i - relu (simplexPrediction (n := 3) 0 i x)) ^ 2 ∂inputLaw 4 S := by
  unfold trial
  exact integral_finset_sum _ (fun _ _ => input_integrable hS hu
    (by unfold simplexPrediction relu; fun_prop))

theorem trial_dense :
    (∫ x, trial x ∂inputLaw 4 0) = 1073/12960 := by
  let f := fun i : Fin 4 =>
    ∫ x, clippingSaving (x i) (simplexPrediction (n := 3) 0 i x) ∂inputLaw 4 0
  have he : ∑ i, f i = 4 * (28/27 * (1/7680)) := by simp [f,integral_saving4]
  have hh (i : Fin 4) : f i =
      (∫ x, (x i - simplexPrediction (n := 3) 0 i x)^2 ∂inputLaw 4 0) -
      (∫ x, (x i - relu (simplexPrediction (n := 3) 0 i x))^2 ∂inputLaw 4 0) := by
    unfold f clippingSaving
    apply integral_sub <;> apply input_integrable le_rfl zero_le_one <;>
      simp only [simplexPrediction, relu] <;> fun_prop
  simp_rw [hh] at he
  rw [Finset.sum_sub_distrib,affine_simplex_loss (n := 3) le_rfl zero_le_one,variance] at he
  rw [trial_integral le_rfl zero_le_one]
  linarith

theorem trial_bound (x : X 4) (hx : x ∈ Icc 0 1) : trial x ≤ 1 := by
  have hsum : (∑ i, x i) ≤ 4 :=
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => show x i ≤ 1 from hx.2 i).trans_eq (by simp)
  have hnon : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx.1 i
  have hs (i : Fin 4) : (x i - relu (simplexPrediction (n := 3) 0 i x))^2 ≤ 1/4 := by
    have h1 := clippingSaving_nonneg (show 0 ≤ x i from hx.1 i)
      (p := simplexPrediction (n := 3) 0 i x)
    unfold clippingSaving at h1
    refine le_trans (sub_nonneg.mp h1) ?_
    have hh : x i - simplexPrediction (n := 3) 0 i x = (∑ j, x j)/4 - 1/2 := by
      rw [simplexPrediction,←Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)]
      norm_num; ring
    rw [hh]
    nlinarith [mul_nonneg hnon (sub_nonneg.mpr hsum)]
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ => hs i).trans_eq (by norm_num)

theorem trial_upper (hS : 0 ≤ S) (hu : S ≤ 1) :
    (∫ x, trial x ∂inputLaw 4 S) ≤ 1073/12960 + 4*S := by
  have h := integral_le_all_active_add_bound hS hu trial_cont trial_bound
  rw [trial_dense] at h
  have hp : (1-S)^4 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hl : 1-4*S ≤ (1-S)^4 := by
    nlinarith only [mul_nonneg (sq_nonneg S) (show 0 ≤ (S-2)^2+2 by positivity)]
  linarith

theorem trial_network :
    ∃ W : Net 3 4, (∀ i j, (W.transpose * W) i j = (if i=j then 1 else 0)-1/4) ∧
      tiedRisk 0 W (fun _ => 1/2) = 1073/12960 ∧
      ∀ S : ℝ, 0 ≤ S → S ≤ 1 → tiedRisk S W (fun _ => 1/2) ≤ 1073/12960 + 4*S := by
  obtain ⟨W,hW⟩ := O4SimplexEncoder.exists_simplex_encoder 3
  have hp (i : Fin 4) (x : X 4) :
      1/2 + ∑ j, (W.transpose * W) i j * x j = simplexPrediction (n := 3) 0 i x := by
    have he := Finset.sum_erase_add Finset.univ x (Finset.mem_univ i)
    have hid : (∑ j : Fin 4, (if i = j then 1 else (0 : ℝ)) * x j) = x i := by simp [ite_mul]
    simp_rw [hW,sub_mul]
    rw [Finset.sum_sub_distrib,hid,← Finset.mul_sum,← he,simplexPrediction]
    norm_num; ring
  have hh (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
      tiedRisk s W (fun _ => 1/2) = ∫ x, trial x ∂inputLaw 4 s := by
    rw [trial_integral hs hs']
    simp only [tiedRisk,hp]
  refine ⟨W,fun i j => ?_, (hh 0 le_rfl zero_le_one).trans trial_dense, fun s hs hs' =>
    (hh s hs hs').trans_le (trial_upper hs hs')⟩
  rw [hW]
  norm_num

#print axioms trial_network

end
end MAIS.O4.Rank
