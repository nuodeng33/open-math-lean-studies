module

public import LogRank.BrookSplitTangent

/-! The two differentiated branches of the physical path give the same marked source. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix Jet Compression
open scoped Classical

variable {Z I : Type} [Fintype Z] [Fintype I] {k : ℕ} {f : Coef Z (k+k)}
    {x : I → R₁ Z (k+k)} {M : Matrix I (I × I) ℝ}

theorem Law.couple_comm (hm : Law M) (F G : I → FieldOf I) :
    couple M F G = couple M G F := by
  funext i
  unfold couple
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [hm.symm,mul_comm]

theorem showAt_splitMark (hf : DegreeLE f k) (hx : Deep (positive₁ Z (k+k)) 1 x)
    (hd : 0 < k+k) (hm : Law M) (w v : I → ℝ) (r : ℝ)
    (B A : I → R₁ Z (k+k)) (i : I) :
    let F := showAt (k+k) (pair₁ f) (r • tint v (chart M (k+k) w x))
    showAt (k+k) (pair₂ f) (r • tint v (chart M (k+k) w
        (pathArg M (k+k) (left Z k ∘ x) (right Z k ∘ x) w)))
      (splitMark M B A i) =
    (2:ℂ) • couple M (F ∘ B) (F ∘ A) i := by
  dsimp only
  rw [splitMark,Pi.add_apply,showAt_add,showAt_fuse_path hf hx hd hm,
    showAt_fuse_path hf hx hd hm,hm.couple_comm _ (_ ∘ B),two_smul]

theorem showAt_splitMark_source (hf : DegreeLE f k) (hx : Deep (positive₁ Z (k+k)) 1 x)
    (hd : 0 < k+k) (hm : Law M) (w v : I → ℝ) (r : ℝ)
    (u : I → R₁ Z (k+k)) (i : I) :
    let A := series M (k+k) (chart M (k+k) w x)
    let F := showAt (k+k) (pair₁ f) (r • tint v (chart M (k+k) w x))
    showAt (k+k) (pair₂ f) (r • tint v (chart M (k+k) w
        (pathArg M (k+k) (left Z k ∘ x) (right Z k ∘ x) w)))
      (splitMark M (u+fuse M u A) A i) =
    (2:ℂ) • couple M (F ∘ (u+fuse M u A)) (F ∘ A) i :=
  showAt_splitMark hf hx hd hm w v r _ _ i

end LogRank.Square.Fast.Brook
