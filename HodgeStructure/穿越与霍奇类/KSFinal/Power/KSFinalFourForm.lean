import KSFinalAlternating

open CliffordAlgebra
namespace KSFinal
noncomputable section

variable {K M N : Type*} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {Q : QuadraticForm K M} {Q' : QuadraticForm K N}

variable {n : ℕ}

namespace Frame
variable (B : Frame Q n)

variable [Invertible (2:K)]
    (h : even Q) (hh : reverse h.val = -h.val) (u : M)
    (hu : h.val * ι Q u = ι Q u * h.val)

include B hh hu in
theorem form_skew (m : M) (x y : even Q) :
    ((pairing h).compRight (act Q u m)) x y = -((pairing h).compRight (act Q u m)) y x := by
  change pairing h x (act Q u m y) = -(pairing h y (act Q u m x))
  rw [← pairing_selfadjoint h u hu, pairing_skew B h hh]

def alternating : (even Q) [⋀^Fin 4]→ₗ[K] K :=
  ∑ i : Fin (n+1), (Q u * Q (B.b i))⁻¹ •
    squareAlternating ((pairing h).compRight (act Q u (B.b i))) (B.form_skew h hh u hu _)

theorem alternating_val (v : Fin 4 → even Q) :
    B.alternating h hh u hu v = B.fourForm h u (v 0) (v 1) (v 2) (v 3) := by
  simp only [alternating,sum_apply,smul_apply,smul_eq_mul,fourForm,contracted,
    inverse_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_sub, ← mul_add]
  rfl

theorem alternating_spin (g : spinGroup Q) :
    (B.alternating h hh u hu).compLinearMap (leftAction g) = B.alternating h hh u hu := by
  apply AlternatingMap.ext
  intro v
  rw [AlternatingMap.compLinearMap_apply,alternating_val,alternating_val,four_invariant]

theorem alternating_independent (D : Frame Q n) :
    B.alternating h hh u hu = D.alternating h hh u hu := by
  apply AlternatingMap.ext
  intro v
  rw [alternating_val,alternating_val,B.four_independent D]

end Frame
end
end KSFinal
