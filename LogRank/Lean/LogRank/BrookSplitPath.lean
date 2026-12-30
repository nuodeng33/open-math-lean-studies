module

public import LogRank.BrookSplitMap
public import LogRank.BrookReadPhysical

/-! On the diagonal, the physical pair functional gives an exact square.
At the endpoint it reads the concatenated physical input. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix Jet Compression WordTransport
open scoped Classical

variable {Z I : Type} [Fintype Z] [Fintype I] {k : ℕ} {f : Coef Z (k+k)}
    {x : I → R₁ Z (k+k)} {M : Matrix I (I × I) ℝ}

omit [Fintype I] in
theorem Deep.word_left (hx : Deep (positive₁ Z (k+k)) 1 x) :
    Deep (positive₂ Z k) 1 (left Z k ∘ x) := by
  intro i
  rw [pow_one,Function.comp_apply,left_mem_positive₂]
  simpa only [pow_one] using hx i

omit [Fintype I] in
theorem Deep.word_right (hx : Deep (positive₁ Z (k+k)) 1 x) :
    Deep (positive₂ Z k) 1 (right Z k ∘ x) := by
  intro i
  rw [pow_one,Function.comp_apply,right_mem_positive₂]
  simpa only [pow_one] using hx i

theorem chart_path_map (hx : Deep (positive₁ Z (k+k)) 1 x)
    (hd : 0 < k+k) (hm : Law M) (w v : I → ℝ) :
    tint v (chart M (k+k) w (pathArg M (k+k) (left Z k ∘ x) (right Z k ∘ x) w)) =
      (left Z k ∘ tint v (chart M (k+k) w x)) +
      (right Z k ∘ tint v (chart M (k+k) w x)) := by
  rw [chart_diagonal hx.word_left hx.word_right hd (positive₂_pow Z k) hm,tint_add,
    tint_map,tint_map,chart_map,chart_map]

theorem chart_path_split (M : Matrix I (I × I) ℝ) (w v : I → ℝ) (x : I → R₁ Z (k+k)) :
    tint v (chart M (k+k) w (split Z k ∘ x)) =
    split Z k ∘ tint v (chart M (k+k) w x) := by
  rw [tint_map,chart_map]

theorem path_letterWord_terminal {U : Op Z (k+k)} (hU : U * Uᵀ = 1) (hd : 0 < k+k) :
    pathArg (changeProduct U) (k+k) (left Z k ∘ letterWord U)
      (right Z k ∘ letterWord U) (fun _ => 1) = split Z k ∘ letterWord U := by
  rw [path_terminal (left_letterWord_deep U) (right_letterWord_deep U) hd
    (positive₂_pow Z k),split_letterWord_fuse hU]

private theorem pos_sum {R : Type} [CommRing R] [Algebra ℝ R] {P : Ideal R}
    {y : I → R} (hy : Deep P 1 y) (g : I → ℝ) : (∑ i, g i • y i) ∈ P := by
  refine P.sum_mem fun i _ => ?_
  simpa only [pow_one,Pi.smul_apply] using hy.scale (g i) i

theorem pair₂_shortExp_square (hf : DegreeLE f k) (hx : Deep (positive₁ Z (k+k)) 1 x)
    (g : I → ℝ) :
    pair₂ f (shortExp (k+k) (∑ i, g i • ((left Z k ∘ x) + (right Z k ∘ x)) i)) =
      (pair₁ f (shortExp (k+k) (∑ i, g i • x i)))^2 := by
  simp only [Pi.add_apply,smul_add,sum_add_distrib]
  rw [shortExp_add (positive₂_pow Z k) (pos_sum hx.word_left g) (pos_sum hx.word_right g),
    ← eval_map,← eval_map,pair₂_left_mul_right hf,sq]

theorem pair₂_shortExp_split (hf : DegreeLE f k) (g : I → ℝ) (x : I → R₁ Z (k+k)) :
    pair₂ f (shortExp (k+k) (∑ i, g i • (split Z k ∘ x) i)) =
    pair₁ (concat f f) (shortExp (k+k) (∑ i, g i • x i)) := by
  rw [← eval_map,pair₂_split hf]

theorem pair₂_path_diagonal (hf : DegreeLE f k) (hx : Deep (positive₁ Z (k+k)) 1 x)
    (hd : 0 < k+k) (hm : Law M) (w v g : I → ℝ) :
    pair₂ f (shortExp (k+k) (∑ i, g i • tint v (chart M (k+k) w
      (pathArg M (k+k) (left Z k ∘ x) (right Z k ∘ x) w)) i)) =
    (pair₁ f (shortExp (k+k) (∑ i, g i • tint v (chart M (k+k) w x) i)))^2 := by
  rw [chart_path_map hx hd hm]
  exact pair₂_shortExp_square hf ((hx.chart_pos M (k+k) w).tint_of v) g

theorem pair₂_path_output (hf : DegreeLE f k) (M : Matrix I (I × I) ℝ)
    (w v g : I → ℝ) (x : I → R₁ Z (k+k)) :
    pair₂ f (shortExp (k+k) (∑ i, g i • tint v (chart M (k+k) w (split Z k ∘ x)) i)) =
    pair₁ (concat f f) (shortExp (k+k) (∑ i, g i • tint v (chart M (k+k) w x) i)) := by
  rw [chart_path_split]
  exact pair₂_shortExp_split hf g _

end LogRank.Square.Fast.Brook
