module

public import LogRank.BrookSurgeNorm

/-! The filtered inverse acts on the first factor before that factor is multiplied. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real Matrix Jet Compression
open scoped Classical
variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H] {d k m n : ℕ}

namespace SourceProof
variable {F : FieldOf I} {X : I → FieldOf I} {M : Matrix I (I × I) ℝ}

theorem degree_start (hf : Within k F) (v : I → ℝ) (i : I) :
    Within (k-1) (start v F i) := (hf.part i).smul _

theorem degree_treat (hx : ∀ i, Within k (X i)) (A : BranchMap I n) (τ : I → ℝ) (o : I) :
    Within k (treat A τ X o) := by
  apply Within.sum
  intro i _
  apply Within.sum
  intro t _
  exact ((within_wordPart (hx i) t).mono (Nat.sub_le _ _)).smul _

theorem degree_shift (hx : ∀ i, Within k (X i)) (M : Matrix I (I × I) ℝ)
    (d : ℕ) (w τ : I → ℝ) (o : I) :
    Within k (shift M d w τ X o) :=
  Within.sum _ fun _ _ => degree_treat hx _ _ _

theorem degree_lift (hf : Within k F) (M : Matrix I (I × I) ℝ) (d : ℕ) (r : ℝ)
    (v : I → ℝ) (o : I) :
    Within (k-1) (liftSeries M d r v F o) := by
  apply Within.sum
  intro n _
  rw [← Complex.ofReal_inv]
  exact (degree_treat (degree_start hf _) _ _ _).smul _

theorem degree_surge (hf : Within k F) (M : Matrix I (I × I) ℝ) (d : ℕ) (r : ℝ)
    (w v b₀ : I → ℝ) (o : I) :
    Within (k-1) (surge M d r w v b₀ F o) := by
  unfold surge
  apply Within.add (degree_start hf _ _)
  apply Within.smul
  apply Within.sum
  intro i _
  apply Within.sum
  intro j _
  exact ((degree_lift (degree_shift (degree_start hf _) _ _ _ _ _) _ _ _ _ _).mono
    (Nat.sub_le _ _)).smul _

end SourceProof

end LogRank.Square.Fast.Brook
