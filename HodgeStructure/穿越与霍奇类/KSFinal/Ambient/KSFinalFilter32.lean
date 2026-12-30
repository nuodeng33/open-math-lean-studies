import KSFinalAllowed

namespace KSFinal
noncomputable section

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]

open Forms
namespace Family
variable {N : Type*} [DecidableEq I] [Fintype I] [Fintype N] [DecidableEq N]
    [Invertible (2:K)] [CharZero K]
    (F : Family K I (Square K N)) (C : (Square K N)ˣ) (hc : C.val.transpose = -C.val)
    (hf : ∀ i, (adjoint C hc).ρ (F.E i) = F.E i)
    (hd : Fintype.card I = 8 ∨ Fintype.card I = 9) (hn : Fintype.card N = 32)

include hd hn hf

theorem filter_sign_fixed (s : Finset I) (x : Square K N)
    (hx : F.signs s x) (hs : (adjoint C hc).ρ x = x) :
    filterRun (F.response (tr K N) * (adjoint C hc).mask) (residuals K (Fintype.card I)) x =
      filterValue (signal K (Fintype.card I) 32) (residuals K (Fintype.card I)) •
      (F.proj (tr K N) x) := by
  have h1 : tr K N 1 = (32:ℕ) := by rw [← hn]; exact Matrix.trace_one
  have h0 : tr K N 1 ≠ 0 := by rw [h1];norm_num
  have hh := (adjoint C hc).mask_fixed hs
  by_cases he : s.card+1 = Fintype.card I
  · have hp := F.missing_one (adjoint C hc) hf (F.common_scalar C hc hf hd hn) (tr K N)
      Matrix.trace_mul_comm h0 s x hs hx he
    have hv := F.response_gain (tr K N) Matrix.trace_mul_comm h1 (by decide) x
    rw [hp] at hv
    rw [hp]
    apply filter_eigen
    rw [mul_apply_eq_comp,hh,hv]
  by_cases hk : Fintype.card I = 9 → s.card%2=0
  · have hl : s.card ∈ allowed (Fintype.card I) :=
      allowed_iff.mpr ⟨Finset.card_le_univ _,he,hk⟩
    have hv := F.residual_eigen (adjoint C hc) (tr K N) Matrix.trace_mul_comm s x hx hh he
    rw [filter_eigen _ _ _ _ hv,filter_zero _ _ (residual_mem hl),zero_smul,
      F.proj_residual (tr K N) Matrix.trace_mul_comm s x hx he,smul_zero]
  obtain ⟨h9,ho⟩ := not_imp.mp hk
  have hz := F.nine_odd (adjoint C hc) hf (F.common_scalar C hc hf hd hn)
    h9 s x hx (by omega)
  rw [hz,map_zero,map_zero,smul_zero]

theorem filter_thirty_two :
    filterRun (F.response (tr K N) * (adjoint C hc).mask) (residuals K (Fintype.card I)) *
      (adjoint C hc).mask =
    filterValue (signal K (Fintype.card I) 32) (residuals K (Fintype.card I)) •
      F.proj (tr K N) := by
  let G := filterRun (F.response (tr K N) * (adjoint C hc).mask) (residuals K (Fintype.card I))
  let c := filterValue (signal K (Fintype.card I) 32) (residuals K (Fintype.card I))
  have ht : ∀ x, x ∈ LinearMap.ker (G*(adjoint C hc).mask - c • F.proj (tr K N)) := by
    apply signs_span F.τ F.τ_involution F.τ_commute
    intro s x hx
    rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
    change G ((adjoint C hc).mask x) = c • F.proj (tr K N) x
    have he := F.filter_sign_fixed C hc hf hd hn s _
      (F.signs_mask (adjoint C hc) hf s x hx) ((adjoint C hc).mask_image x)
    have hp := F.proj_mask (adjoint C hc) hf (tr K N) Matrix.trace_mul_comm (adjoint_trace C hc)
    exact he.trans (congrArg (c • ·) (DFunLike.congr_fun hp x))
  exact LinearMap.ext fun x => sub_eq_zero.mp (show (G*(adjoint C hc).mask) x -
    (c • F.proj (tr K N)) x = 0 from LinearMap.mem_ker.mp (ht x))

end Family
end
end KSFinal
