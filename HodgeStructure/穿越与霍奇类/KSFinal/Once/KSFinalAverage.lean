import KSFinalCenterScalar

namespace KSFinal
noncomputable section

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]

variable {r : ℕ} {Z : Subalgebra K A} {L : A →ₗ[K] K}


namespace TraceFrame

variable (B : TraceFrame Z L r) (hl : ∀ x y, L (x*y)=L (y*x))
    (hz : ScalarCenter Z) (hL : L 1 ≠ 0) (hr : (r:K) ≠ 0)

/-- The rational projection attached to the full coefficient algebra Z. -/
def average := (L 1 / (r:K)) • B.raw

theorem average_val (x : A) :
    B.average x = (L 1 / (r:K)) • ∑ i, B.b i * x * B.w i := rfl

theorem average_left (x y : A) (hx : ∀ z ∈ Z, z*x = x*z) :
    B.average (x*y) = x*B.average y := by
  simp only [average,LinearMap.smul_apply,B.raw_left _ y hx,mul_smul_comm]

include hl

theorem average_commutes (x z : A) (hc : z ∈ Z) :
    z * B.average x = B.average x * z := by
  simp only [average,LinearMap.smul_apply,mul_smul_comm,smul_mul_assoc,B.raw_commutes hl x z hc]

include hz hL

theorem raw_identity : B.raw 1 = ((r:K) / L 1) • (1:A) := by
  obtain ⟨c,hc⟩ := hz _ (B.raw_mem 1 Z.one_mem) (B.raw_commutes hl _)
  have h : c = (r:K) / L 1 := by
    rw [eq_div_iff hL]
    have ht := congrArg L hc
    rw [map_smul,smul_eq_mul,raw_val,map_sum] at ht
    simp only [mul_one,B.diag,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul] at ht
    exact ht
  rw [← hc,h]

include hr

theorem average_trace (x : A) : L (B.average x) = L x := by
  rw [average,LinearMap.smul_apply,map_smul,smul_eq_mul,B.raw_trace hl,
    (B.swap hl).raw_identity hl hz hL,smul_mul_assoc,one_mul,map_smul,smul_eq_mul,
    ← mul_assoc,div_mul_div_cancel₀ hr,div_self hL,one_mul]

theorem average_scalar (x : A) (hx : x ∈ Z) :
    B.average x = (L x / L 1) • (1:A) := by
  have hm : B.average x ∈ Z := Z.smul_mem (B.raw_mem _ hx) _
  obtain ⟨c,hc⟩ := hz _ hm (B.average_commutes hl _)
  have he : c = L x / L 1 := by
    rw [eq_div_iff hL]
    have hh := congrArg L hc
    rw [map_smul,smul_eq_mul,B.average_trace hl hz hL hr] at hh
    exact hh
  rw [← hc,he]

theorem average_fixes (x : A) (hx : ∀ z ∈ Z, z*x=x*z) : B.average x = x := by
  have h := B.average_left x 1 hx
  rw [mul_one,B.average_scalar hl hz hL hr 1 Z.one_mem,div_self hL,one_smul,mul_one] at h
  exact h

theorem average_iff (x : A) : B.average x = x ↔ ∀ z ∈ Z, z*x=x*z :=
  ⟨fun h z hz => by simpa only [h] using B.average_commutes hl x z hz,
    B.average_fixes hl hz hL hr x⟩

theorem average_idempotent : B.average * B.average = B.average := by
  apply LinearMap.ext
  intro x
  exact B.average_fixes hl hz hL hr _ (B.average_commutes hl _)

end TraceFrame

end
end KSFinal
