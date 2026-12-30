module

public import LogRank.BrookStream
public import LogRank.BrookSplitMap
public import LogRank.BrookPlug

/-! Point evaluations commute with the moving chart.  A weakly continuous mark
makes an ordinary continuous scalar integrand. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open scoped Classical

variable {I R : Type} [CommRing R] [Algebra ℝ R] {X : ℝ → I → R}
    {P : Ideal R} {d n : ℕ}

open Finset Matrix WordTransport

def streamMark (X : ℝ → I → R) (L : R →ₗ[ℝ] ℝ) (s : ℝ) (u : R) :
    streamRing X →ₗ[ℝ] ℝ :=
  (wordShift L u).comp (streamEval X s).toLinearMap

theorem streamMark_apply (X : ℝ → I → R) (L : R →ₗ[ℝ] ℝ) (s : ℝ) (u : R)
    (a : streamRing X) : streamMark X L s u a = L (u * streamEval X s a) := rfl

theorem streamMark_top (hp : P^(d+1) = ⊥) {a : streamRing X}
    (ha : a ∈ streamIdeal X P ^ d) {u : R} (hu : u ∈ P) (s : ℝ) (L : R →ₗ[ℝ] ℝ) :
    streamMark X L s u a = 0 := by
  have hh := Ideal.mul_mem_mul hu (stream_map_pow ha s)
  rw [← pow_succ',hp,Ideal.mem_bot] at hh
  rw [streamMark_apply,hh,map_zero]

theorem stream_product_continuous [FiniteDimensional ℝ R]
    (hx' : ∀ t, ∃ u, Tangent X u t) {u : ℝ → R}
    (hu : ∀ L : R →ₗ[ℝ] ℝ, Continuous fun s => L (u s))
    (a : streamRing X) (L : R →ₗ[ℝ] ℝ) :
    Continuous (fun s => L (u s * streamEval X s a)) := by
  let B := Module.finBasis ℝ R
  have he (s : ℝ) :
      L (u s * streamEval X s a) =
      ∑ i, (B.coord i (u s)) * wordShift L (B i) (streamEval X s a) := by
    conv_lhs => rw [← B.sum_repr (u s)]
    simp only [Finset.sum_mul,map_sum,smul_mul_assoc,map_smul,smul_eq_mul,wordShift_apply]
    rfl
  simp only [he]
  apply continuous_finsetSum
  exact fun i _ => (hu (B.coord i)).mul (stream_continuous hx' a (wordShift L (B i)))

variable [Fintype I]

theorem streamEval_chart (X : ℝ → I → R) (s : ℝ) (M : Matrix I (I × I) ℝ)
    (d : ℕ) (w : I → ℝ) :
    streamEval X s ∘ chart M d w (streamArg X) = chart M d w (X s) := by
  rw [WordTransport.chart_map,streamEval_args]

theorem streamEval_tone (X : ℝ → I → R) (s : ℝ) (M : Matrix I (I × I) ℝ)
    (d : ℕ) (w v : I → ℝ) (r : ℝ) :
    streamEval X s ∘ tone r v (chart M d w (streamArg X)) =
    tone r v (chart M d w (X s)) := by
  funext i
  rw [Function.comp_apply,tone_unpack,tone_unpack,map_smul,
    ← congrFun (streamEval_chart X s M d w) i]
  rfl

theorem showAt_streamMark (X : ℝ → I → R) (s : ℝ) (M : Matrix I (I × I) ℝ)
    (d : ℕ) (w v : I → ℝ) (r : ℝ) (L : R →ₗ[ℝ] ℝ) (u : R) :
    showAt d (streamMark X L s u) (tone r v (chart M d w (streamArg X))) 1 =
      showAt d L (tone r v (chart M d w (X s))) u := by
  apply (showAt_within ..).real_ext (showAt_within ..)
  intro g
  rw [showAt_real,one_mul,streamMark_apply,eval_map,streamEval_tone,showAt_real]

end LogRank.Square.Fast.Brook
