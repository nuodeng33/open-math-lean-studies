import SixPhysicalFree
open Polynomial MultiplicationBudget Set
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000

def sixNormSlots (T:ℝ) (a:Fin 33→ℝ) (k:Fin 33):ℝ :=
  a k * T^((if k.val%2=0 then 16 else 14)-k.val/2)

/-- The actual weighted normalization is a scalar output T^16 in
the original X variable; the missing odd slot31 is zero. -/
theorem sixNormSlots_decode (T c γ:ℝ) (a:Fin 33→ℝ) (h31:a 31=0):
    decodeSlots (evenGenerator T c) (oddGenerator T γ) (sixNormSlots T a)=
      T^16 • decodeSlots ((X:P)^2+C c) (C γ*X) a := by
  let Z: P := (X:P)^2+C c
  let U: P := C γ*X
  have hZ:evenGenerator T c=T•Z:=by rw [evenGenerator,smul_eq_C_mul]
  have hU:oddGenerator T γ=T^2•U:=by
    unfold oddGenerator U
    simp only [smul_eq_C_mul,map_mul]
    ring
  rw [hZ,hU]
  unfold decodeSlots
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk:k.val%2=0
  · have hsum:16-k.val/2+k.val/2=16:=by omega
    have hp:T^(16-k.val/2)*T^(k.val/2)=T^16:=by rw [←pow_add,hsum]
    simp only [sixNormSlots,ite_eq_left hk,slotBasis,mul_one,smul_pow,smul_smul]
    rw [mul_assoc,hp]
    congr 1
    ring
  · by_cases h:k.val=31
    · have he:k=31:=Fin.ext h
      subst k
      simp [sixNormSlots,h31]
    · have hsum:14-k.val/2+k.val/2+2=16:=by omega
      have hp:T^(14-k.val/2)*T^(k.val/2)*T^2=T^16:=by rw [←pow_add,←pow_add,hsum]
      simp only [sixNormSlots,ite_eq_right hk,slotBasis,smul_pow,smul_mul_smul_comm,smul_smul]
      have hscalar:a k*T^(14-k.val/2)*(T^(k.val/2)*T^2)=T^16*a k:=by
        rw [show a k*T^(14-k.val/2)*(T^(k.val/2)*T^2)=
          a k*(T^(14-k.val/2)*T^(k.val/2)*T^2) by ring,hp]
        ring
      rw [hscalar]

theorem sixNormSlots_recover (T c γ:ℝ) (a:Fin 33→ℝ) (hT:T≠0) (h31:a 31=0)
    (h:Computes (inputs ℝ) 6
      (decodeSlots (evenGenerator T c) (oddGenerator T γ) (sixNormSlots T a))):
    Computes (inputs ℝ) 6 (decodeSlots ((X:P)^2+C c) (C γ*X) a) := by
  rw [sixNormSlots_decode T c γ a h31] at h
  have hv:=h.scaleOutput ((T^16)⁻¹)
  rw [smul_smul,inv_mul_cancel₀ (pow_ne_zero _ hT),one_smul] at hv
  exact hv

#print axioms sixNormSlots_decode
#print axioms sixNormSlots_recover
end
end ChapterSixVolume
