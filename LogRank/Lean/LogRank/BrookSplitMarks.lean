module

public import LogRank.BrookSplitShow
public import LogRank.BrookObservablePart

/-! Physical degree bounds and evaluation with separate marks on the two halves. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix Jet Compression WordTransport
open scoped Classical

variable {Z I : Type} [Fintype Z] [Fintype I] {d k m n : ℕ}
    {f : Coef Z d} {x : I → R₁ Z d} {c : R₁ Z d}

theorem showAt_pair₁_grade (hf : DegreeLE f k) (hx : Deep (positive₁ Z d) 1 x)
    (hc : c ∈ positive₁ Z d ^ m) : Within (k-m) (showAt d (pair₁ f) x c) := by
  apply showAt_cut
  intro j hj
  funext p
  rw [tensorRead,wordShift_apply]
  apply pair₁_vanish (n := m+j) hf _ (by omega)
  rw [pow_add]
  exact Ideal.mul_mem_mul hc (hx.word_prod p)

theorem showAt_pair₁_within (hf : DegreeLE f k) (hx : Deep (positive₁ Z d) 1 x)
    (c : R₁ Z d) : Within k (showAt d (pair₁ f) x c) :=
  showAt_pair₁_grade (m := 0) hf hx (by simp)

theorem showAt_pair₁_chart (hf : DegreeLE f k) (hx : Deep (positive₁ Z d) 1 x)
    (M : Matrix I (I × I) ℝ) (w v : I → ℝ) (r : ℝ) (c : R₁ Z d) :
    Within k (showAt d (pair₁ f) (r • tint v (chart M d w x)) c) :=
  showAt_pair₁_within hf (((hx.chart_pos M d w).tint_of v).scale r) c

variable {f₀ : Coef Z (k+k)} {z : I → R₁ Z (k+k)}

theorem showAt_split_mark (hf : DegreeLE f₀ k) (z : I → R₁ Z (k+k))
    (a : R₁ Z (k+k)) :
    showAt (k+k) (pair₂ f₀) (split Z k ∘ z) (split Z k a) =
    showAt (k+k) (pair₁ (concat f₀ f₀)) z a := by
  apply (showAt_within ..).real_ext (showAt_within ..)
  intro g
  rw [showAt_real,showAt_real,← eval_map,← map_mul,pair₂_split hf]

theorem showAt_product_mark (hf : DegreeLE f₀ k)
    (hz : Deep (positive₁ Z (k+k)) 1 z) (a b : R₁ Z (k+k)) :
    showAt (k+k) (pair₂ f₀) ((left Z k ∘ z)+(right Z k ∘ z)) (left Z k a * right Z k b) =
    showAt (k+k) (pair₁ f₀) z a * showAt (k+k) (pair₁ f₀) z b := by
  apply (showAt_within ..).real_ext ((showAt_within ..).mul (showAt_within ..))
  intro g
  have hl (F : R₁ Z (k+k) →ₐ[ℝ] R₂ Z k) (h : Deep (positive₂ Z k) 1 (F ∘ z)) :
      (∑ i, g i • (F ∘ z) i) ∈ positive₂ Z k := by
    refine (positive₂ Z k).sum_mem fun i _ => ?_
    simpa only [pow_one,Pi.smul_apply] using h.scale (g i) i
  rw [Pi.mul_apply,showAt_real,showAt_real,showAt_real]
  simp only [Pi.add_apply,smul_add,sum_add_distrib]
  rw [shortExp_add (positive₂_pow Z k) (hl _ hz.word_left) (hl _ hz.word_right),
    ← eval_map,← eval_map,mul_mul_mul_comm,← map_mul,← map_mul,pair₂_left_mul_right hf,
    Complex.ofReal_mul]

theorem showAt_fuse_mark (hf : DegreeLE f₀ k) (hz : Deep (positive₁ Z (k+k)) 1 z)
    (M : Matrix I (I × I) ℝ) (a b : I → R₁ Z (k+k)) (i : I) :
    showAt (k+k) (pair₂ f₀) ((left Z k ∘ z)+(right Z k ∘ z))
      (fuse M (left Z k ∘ a) (right Z k ∘ b) i) =
    couple M (showAt (k+k) (pair₁ f₀) z ∘ a) (showAt (k+k) (pair₁ f₀) z ∘ b) i := by
  simp only [fuse,showAt_sum,showAt_smul,Function.comp_apply,showAt_product_mark hf hz,couple]

theorem showAt_fuse_path (hf : DegreeLE f₀ k) (hz : Deep (positive₁ Z (k+k)) 1 z)
    {M : Matrix I (I × I) ℝ} (hd : 0 < k+k) (hm : Law M) (w v : I → ℝ) (r : ℝ)
    (a b : I → R₁ Z (k+k)) (i : I) :
    let F := showAt (k+k) (pair₁ f₀) (r • tint v (chart M (k+k) w z))
    showAt (k+k) (pair₂ f₀) (r • tint v (chart M (k+k) w
        (pathArg M (k+k) (left Z k ∘ z) (right Z k ∘ z) w)))
      (fuse M (left Z k ∘ a) (right Z k ∘ b) i) =
    couple M (F ∘ a) (F ∘ b) i := by
  let u := tint v (chart M (k+k) w z)
  have he (H : R₁ Z (k+k) →ₐ[ℝ] R₂ Z k) : r • (H ∘ u) = H ∘ (r • u) :=
    funext fun j => (map_smul H r (u j)).symm
  dsimp only
  rw [chart_path_map hz hd hm,smul_add,he,he]
  exact showAt_fuse_mark hf (((hz.chart_pos M (k+k) w).tint_of v).scale r) M a b i

end LogRank.Square.Fast.Brook
