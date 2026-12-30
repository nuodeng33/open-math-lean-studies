module

public import LogRank.BrookSplitMarks

/-! Differentiate the two-slot physical path using just one unshifted chart. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix Jet Compression WordTransport
open scoped Classical

variable {Z I : Type} [Fintype Z] [Fintype I] {k d : ℕ}
    {w : ℝ → I → ℝ} {t : ℝ} {M : Matrix I (I × I) ℝ}

section Hom

variable {R S : Type} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S]
    {x u : I → R}

theorem Tangent.chart_map (F : R →ₐ[ℝ] S)
    (h : Tangent (fun a => chart M d (w a) x) u t) :
    Tangent (fun a => chart M d (w a) (F ∘ x)) (F ∘ u) t := by
  have he (a) : chart M d (w a) (F ∘ x) = F ∘ chart M d (w a) x :=
    (WordTransport.chart_map F M d (w a) x).symm
  simp only [he]
  exact Tangent.of_pi fun i => (h.coord i).map F.toLinearMap

theorem series_chart_map (F : R →ₐ[ℝ] S) (M : Matrix I (I × I) ℝ) (d : ℕ)
    (v : I → ℝ) (x : I → R) :
    F ∘ series M d (chart M d v x) = series M d (chart M d v (F ∘ x)) := by
  rw [series_map,WordTransport.chart_map]

theorem series_tangent_map (F : R →ₐ[ℝ] S) (M : Matrix I (I × I) ℝ) (d : ℕ)
    (v : I → ℝ) (x u : I → R) :
    F ∘ (u + fuse M u (series M d (chart M d v x))) =
      (F ∘ u) + fuse M (F ∘ u) (series M d (chart M d v (F ∘ x))) := by
  rw [← series_chart_map,← fuse_map]
  exact funext fun i => map_add F (u i) _

end Hom

variable {x u : I → R₁ Z (k+k)}

def splitMark (M : Matrix I (I × I) ℝ) (B A : I → R₁ Z (k+k)) : I → R₂ Z k :=
  fuse M (left Z k ∘ B) (right Z k ∘ A) + fuse M (left Z k ∘ A) (right Z k ∘ B)

theorem path_tangent_words (hx : Deep (positive₁ Z (k+k)) 1 x)
    (hd : 0 < k+k) (hm : Law M)
    (hu : Tangent (fun s => chart M (k+k) (w s) x) u t)
    (hu' : Deep (positive₁ Z (k+k)) 1 u) :
    let A := series M (k+k) (chart M (k+k) (w t) x)
    Tangent (fun s => pathArg M (k+k) (left Z k ∘ x) (right Z k ∘ x) (w s))
      (splitMark M (u+fuse M u A) A) t := by
  dsimp only
  rw [splitMark,series_tangent_map,series_tangent_map,series_chart_map,series_chart_map]
  exact path_tangent hd (positive₂_pow Z k) hm hx.word_left hx.word_right
    (hu.chart_map (left Z k)) hu'.word_left (hu.chart_map (right Z k)) hu'.word_right

theorem splitMark_deep (M : Matrix I (I × I) ℝ)
    (hx : Deep (positive₁ Z (k+k)) 1 x) (hu : Deep (positive₁ Z (k+k)) 1 u) :
    Deep (positive₂ Z k) 2 (splitMark M u x) :=
  (hu.word_left.fused hx.word_right M).add (hx.word_left.fused hu.word_right M)

end LogRank.Square.Fast.Brook
