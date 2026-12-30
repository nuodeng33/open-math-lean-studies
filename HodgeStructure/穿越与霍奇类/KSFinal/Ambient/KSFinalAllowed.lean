import KSFinalWitness32

namespace KSFinal
noncomputable section

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]


/-- Negative-sign cardinalities appearing on the residual self-adjoint space
    in dimension thirty-two, at eight or nine Clifford directions. -/
def allowed (d : ℕ) : Finset ℕ :=
  (Finset.range (d+1)).filter fun k => k+1 ≠ d ∧ (d = 9 → k%2=0)

theorem allowed_iff {d k : ℕ} :
    k ∈ allowed d ↔ k ≤ d ∧ k+1 ≠ d ∧ (d = 9 → k%2=0) := by
  simp only [allowed,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]

theorem allowed_eight : allowed 8 = {0,1,2,3,4,5,6,8} := by decide +kernel

theorem allowed_nine : allowed 9 = {0,2,4,6} := by decide +kernel

theorem count_eight : (allowed 8).card = 8 := by decide +kernel

theorem count_nine : (allowed 9).card = 4 := by decide +kernel

def residuals (K : Type*) [Field K] (d : ℕ) : List K :=
  (allowed d).toList.map (signLevel K d)

theorem residual_mem {d k : ℕ} (h : k ∈ allowed d) :
    signLevel K d k ∈ residuals K d :=
  List.mem_map.mpr ⟨k,Finset.mem_toList.mpr h,rfl⟩

theorem allowed_injective [CharZero K] (d : ℕ) :
    Function.Injective (fun k : allowed d => signLevel K d k.val) := by
  intro i j h
  apply Subtype.ext
  exact Nat.cast_injective (R := K)
    (mul_left_cancel₀ (show (4:K) ≠ 0 by norm_num) (sub_left_inj.mp h))

theorem separates_residuals [CharZero K] (d m : ℕ) (hm : 4 < m) :
    signal K d m ∉ residuals K d := by
  intro h
  obtain ⟨i,hi,he⟩ := List.mem_map.mp h
  have hlt := (allowed_iff.mp (Finset.mem_toList.mp hi)).1
  exact signal_separated (K := K) m d hm (List.mem_map.mpr
    ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le hlt),he⟩)

namespace Family

variable [DecidableEq I] [Fintype I] (F : Family K I A) (J : Adjoint K A)
    (hf : ∀ i, J.ρ (F.E i)=F.E i) [Invertible (2:K)]
include hf

omit [Fintype I] in
theorem signs_mask (s : Finset I) (x : A) (hx : F.signs s x) : F.signs s (J.mask x) := by
  intro i
  rw [Adjoint.mask_val,map_smul,map_add,← F.τ_adjoint J hf i x,hx i]
  split
  · rw [map_neg, ← neg_add,smul_neg]
  · rfl

omit hf in
theorem residual_eigen (L : A →ₗ[K] K) (hL : ∀ x y, L (x*y)=L (y*x)) (s : Finset I)
    (x : A) (hx : F.signs s x) (hh : J.mask x = x) (hs : s.card+1 ≠ Fintype.card I) :
    (F.response L * J.mask) x = signLevel K (Fintype.card I) s.card • x := by
  change F.response L (J.mask x) = _
  rw [hh,F.response_val,F.proj_residual L hL s x hx hs,smul_zero,zero_sub,
     sum_signs s F.τ x hx,smul_smul, ← neg_smul, signLevel]
  congr 1
  ring

end Family

end
end KSFinal
