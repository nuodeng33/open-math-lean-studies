module

public import LogRank.BrookChartMerge
public import LogRank.BrookExp

/-! Transporting the nilpotent chart and its scalar exponential by a real algebra map. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook.WordTransport

open Finset Matrix
open scoped Classical

variable {I : Type} [Fintype I]
    {R S : Type} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S]

omit [Fintype I] in
theorem tint_map (F : R →ₐ[ℝ] S) (w : I → ℝ) (x : I → R) :
    F ∘ tint w x = tint w (F ∘ x) := by
  funext i
  simp only [Function.comp_apply,tint,map_smul]

theorem fuse_map (F : R →ₐ[ℝ] S) (M : Matrix I (I × I) ℝ) (x y : I → R) :
    F ∘ fuse M x y = fuse M (F ∘ x) (F ∘ y) := by
  funext i
  simp only [Function.comp_apply,fuse,map_sum,map_smul,map_mul]

theorem strand_map (F : R →ₐ[ℝ] S) (M : Matrix I (I × I) ℝ) (x : I → R) (n : ℕ) :
    F ∘ strand M x n = strand M (F ∘ x) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [strand_succ,strand_succ,fuse_map,ih]

theorem series_map (F : R →ₐ[ℝ] S) (M : Matrix I (I × I) ℝ) (d : ℕ) (x : I → R) :
    F ∘ series M d x = series M d (F ∘ x) := by
  funext i
  simp only [Function.comp_apply,series,Finset.sum_apply,Pi.smul_apply,map_sum,map_smul]
  exact sum_congr rfl fun n _ => congrArg (((n+1).factorial:ℝ)⁻¹ • ·)
    (congrFun (strand_map F M x n) i)

theorem build_map (F : R →ₐ[ℝ] S) (M : Matrix I (I × I) ℝ) (d : ℕ)
    (w : I → ℝ) (x : I → R) (n : ℕ) :
    F ∘ build M d w x n = build M d w (F ∘ x) n := by
  induction n with
  | zero => funext i; simp [build]
  | succ n ih =>
    rw [build,build,tint_map]
    congr 1
    have sub_map (u v : I → R) : F ∘ (u-v) = (F ∘ u) - (F ∘ v) :=
      funext fun i => map_sub F (u i) (v i)
    rw [sub_map,sub_map,series_map,ih]

theorem chart_map (F : R →ₐ[ℝ] S) (M : Matrix I (I × I) ℝ) (d : ℕ)
    (w : I → ℝ) (x : I → R) :
    F ∘ chart M d w x = chart M d w (F ∘ x) := build_map F M d w x d

theorem exp_map (F : R →ₐ[ℝ] S) (d : ℕ) (x : R) :
    F (shortExp d x) = shortExp d (F x) := by
  simp only [shortExp,map_sum,map_smul,map_pow]

theorem eval_map (F : R →ₐ[ℝ] S) (d : ℕ) (g : I → ℝ) (x : I → R) :
    F (shortExp d (∑ i, g i • x i)) =
      shortExp d (∑ i, g i • (F ∘ x) i) := by
  rw [exp_map]
  simp only [map_sum,map_smul,Function.comp_apply]

end LogRank.Square.Fast.Brook.WordTransport
