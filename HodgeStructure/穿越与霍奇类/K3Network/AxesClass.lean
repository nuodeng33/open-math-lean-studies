import AxesGap

namespace KSAxes
open Matrix
variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]

def SameClass (x y : K) : Prop := ∃ u : K, u ≠ 0 ∧ x = y * u ^ 2

theorem cancel (c x y : K) (hc : c ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (a : ∃ u : K, c * x = u ^ 2) (b : ∃ v : K, c * y = v ^ 2) : SameClass x y := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  have vu : u ≠ 0 := by
    intro z
    exact mul_ne_zero hc hx (by rw [hu,z,sq,zero_mul])
  have vv : v ≠ 0 := by
    intro z
    exact mul_ne_zero hc hy (by rw [hv,z,sq,zero_mul])
  refine ⟨u / v, div_ne_zero vu vv, ?_⟩
  rw [div_pow, ← mul_div_assoc]
  apply (eq_div_iff (pow_ne_zero 2 vv)).2
  rw [←hu, ←hv]
  ring

theorem sameGap [CharZero K] (Q F G : Matrix I I K) (hq : Qᵀ = Q)
    (hn : Q.det ≠ 0)
    (hf : Fᵀ * Q * F = Q) (hg : Gᵀ * Q * G = Q)
    (df : F.det = 1) (dg : G.det = 1)
    (nf : gap F ≠ 0) (ng : gap G ≠ 0) :
    SameClass (gap F) (gap G) :=
  cancel _ _ _ hn nf ng (gapSquare Q F hq hf df) (gapSquare Q G hq hg dg)

end KSAxes
