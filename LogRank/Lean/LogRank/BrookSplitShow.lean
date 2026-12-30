module

public import LogRank.BrookSplitPath
public import LogRank.BrookReadShow

/-! The physical path gives an exact identity of complex polynomial observables. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix Jet Compression
open scoped Classical

variable {Z I : Type} [Fintype Z] [Fintype I] {k : ℕ} {f : Coef Z (k+k)}
    {x : I → R₁ Z (k+k)} {M : Matrix I (I × I) ℝ}

theorem showAt_path_diagonal (hf : DegreeLE f k) (hx : Deep (positive₁ Z (k+k)) 1 x)
    (hd : 0 < k+k) (hm : Law M) (w v : I → ℝ) (r : ℝ) :
    let F := showAt (k+k) (pair₁ f) (r • tint v (chart M (k+k) w x)) 1
    showAt (k+k) (pair₂ f) (r • tint v (chart M (k+k) w
      (pathArg M (k+k) (left Z k ∘ x) (right Z k ∘ x) w))) 1 = F * F := by
  dsimp only
  apply (showAt_within ..).real_ext ((showAt_within ..).mul (showAt_within ..))
  intro g
  simp only [Pi.mul_apply,showAt_real_scale]
  rw [pair₂_path_diagonal hf hx hd hm w v (fun i => r*g i),sq,Complex.ofReal_mul]

theorem showAt_path_output (hf : DegreeLE f k) (M : Matrix I (I × I) ℝ)
    (w v : I → ℝ) (r : ℝ) (x : I → R₁ Z (k+k)) :
    showAt (k+k) (pair₂ f) (r • tint v (chart M (k+k) w (split Z k ∘ x))) 1 =
    showAt (k+k) (pair₁ (concat f f)) (r • tint v (chart M (k+k) w x)) 1 := by
  apply (showAt_within ..).real_ext (showAt_within ..)
  intro g
  rw [showAt_real_scale,showAt_real_scale,pair₂_path_output hf]

theorem showAt_path_terminal (hf : DegreeLE f k) {U : Op Z (k+k)} (hU : U * Uᵀ = 1)
    (hd : 0 < k+k) (w v : Key Z (k+k) → ℝ) (r : ℝ) :
    let D := letterWord U
    let M := changeProduct U
    showAt (k+k) (pair₂ f) (r • tint v (chart M (k+k) w
      (pathArg M (k+k) (left Z k ∘ D) (right Z k ∘ D) (fun _ => 1)))) 1 =
    showAt (k+k) (pair₁ (concat f f)) (r • tint v (chart M (k+k) w D)) 1 := by
  dsimp only
  rw [path_letterWord_terminal hU hd,showAt_path_output hf]

end LogRank.Square.Fast.Brook
