import KSFinalAmplified

namespace KSFinal
noncomputable section

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]


namespace Family

variable {B : Type*} [Ring B] [Algebra K B] (F : Family K I A) (e : A ≃ₐ[K] B)

def transport : Family K I B where
  E i := e (F.E i)
  ν := F.ν
  nz := F.nz
  sq i := by rw [← map_mul, F.sq, map_smul,map_one]
  anti i j h := by rw [← map_mul, F.anti i j h,map_neg,map_mul]

theorem transport_τ (i : I) (x : A) :
    (F.transport e).τ i (e x) = e (F.τ i x) := by
  apply ((F.transport e).isUnit i).mul_right_cancel
  rw [(F.transport e).shift]
  change e (F.E i) * e x = e (F.τ i x) * e (F.E i)
  rw [← map_mul,← map_mul,F.shift]

variable [Fintype I] (L : A →ₗ[K] K) (L' : B →ₗ[K] K) (h : ∀ x, L' (e x)=L x)
include h

theorem transport_projection (x : A) :
    (F.transport e).proj L' (e x) = e (F.proj L x) := by
  have h1 : L' 1 = L 1 := by rw [← h 1,map_one e]
  rw [proj_val,proj_val,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ((F.ν i * L' 1)⁻¹ * L' (e (F.E i) * e x)) • e (F.E i) = _
  rw [h1, ← map_mul,h,map_smul]

theorem transport_response (x : A) :
    (F.transport e).response L' (e x) = e (F.response L x) := by
  have h1 : L' 1 = L 1 := by rw [← h 1,map_one e]
  rw [response_val,response_val,h1,F.transport_projection e L L' h,map_sub,map_smul,
    map_smul,map_sum]
  simp only [F.transport_τ]

end Family

end
end KSFinal
