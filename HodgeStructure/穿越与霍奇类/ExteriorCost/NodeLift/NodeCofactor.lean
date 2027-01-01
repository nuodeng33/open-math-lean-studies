import NodeReduce
import Mathlib.LinearAlgebra.Span.Defs

open Matrix
namespace NodeLift
variable {R ι : Type*} [CommRing R] [DecidableEq ι] [Fintype ι]

def cofactors (X : Matrix ι ι R) (e : R) : Set R :=
  Set.range fun p : ι × ι => e * X.adjugate p.1 p.2

theorem span_trace (X : Matrix ι ι R) (e a : R)
    (ha : a ∈ Submodule.span R (cofactors X e)) :
    ∃ H : Matrix ι ι R, a = e * (X.adjugate * H).trace := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨⟨i,j⟩,rfl⟩
    refine ⟨single j i (1:R),?_⟩
    simp [trace_mul_single]
  | zero => exact ⟨0,by simp⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨M,rfl⟩ := ha
    obtain ⟨N,rfl⟩ := hb
    exact ⟨M+N,by rw [mul_add,trace_add,mul_add]⟩
  | smul c _ _ ha =>
    obtain ⟨M,rfl⟩ := ha
    exact ⟨c • M,by rw [Matrix.mul_smul,trace_smul,smul_eq_mul,smul_eq_mul,mul_left_comm]⟩

end NodeLift
