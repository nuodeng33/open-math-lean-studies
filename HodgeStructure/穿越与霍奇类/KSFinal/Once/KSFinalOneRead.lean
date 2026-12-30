import KSFinalOneMode

namespace KSFinal
noncomputable section

open Polynomial
namespace Forms

variable {K I N : Type*} [Field K] [DecidableEq I] [Fintype I] [Fintype N] [DecidableEq N]
    [Invertible (2:K)] [CharZero K] (F : Family K I (Square K N))
    (C : (Square K N)ˣ) (hc : C.val.transpose = -C.val)

variable (hf : ∀ i, (F.E i).transpose * C.val = C.val * F.E i)
    (hn : Fintype.card N = 32) (hd : Fintype.card I = 9)


/-- This expression only uses the marked line, the supplied coefficient
    algebra, the skew form, and one contraction of the supplied four-form.
    The eight target axes are not arguments. -/
def oneRead {Z : Subalgebra K (Square K N)} (B : TraceFrame Z (tr K N) 4)
    (e : Square K N) (ν a : K) (ω : Fourth K N) : Module.End K (Square K N) :=
  (48:K)⁻¹ • (B.average * lineMask e ν *
    (measure C hc ω + (4 - 2*a) • (adjoint C hc).mask))

omit [CharZero K] in
theorem oneRead_val {Z : Subalgebra K (Square K N)} (B : TraceFrame Z (tr K N) 4)
    (e : Square K N) (ν a : K) (ω : Fourth K N) (x : Square K N) :
    oneRead C hc B e ν a ω x =
    (48:K)⁻¹ • B.average (lineMask e ν (measure C hc ω x +
      (4 - 2*a) • (adjoint C hc).mask x)) := rfl

omit [CharZero K] in
theorem oneRead_homogeneous {Z : Subalgebra K (Square K N)} (B : TraceFrame Z (tr K N) 4)
    (e : Square K N) (ν a c : K) (h : c ≠ 0) (ω : Fourth K N) :
    oneRead C hc B (c • e) (c^2 * ν) a ω = oneRead C hc B e ν a ω := by
  rw [oneRead,oneRead,lineMask_homogeneous e ν c h]

omit [CharZero K] in
theorem measure_mask (ω : Fourth K N) (x : Square K N) :
    measure C hc ω ((adjoint C hc).mask x) = measure C hc ω x := by
  rw [measure_val,measure_val,(adjoint C hc).mask_fixed ((adjoint C hc).mask_image x)]

include hf hn hd

/-- Every trace-dual pair and every weight works, including collision weights. -/
theorem one_read (j : I) (a : K) (B : TraceFrame F.Z (tr K N) 4) :
    oneRead C hc B (F.E j) (F.ν j) a (weighted F C j a) =
      (eraseAxis F j).proj (tr K N) := by
  let T := oneRead C hc B (F.E j) (F.ν j) a (weighted F C j a)
  let P := (eraseAxis F j).proj (tr K N)
  let H := (adjoint C hc).mask
  have h' := fun i => (adjoint_fixed C hc _).mpr (hf i)
  have hp : P * H = P := (eraseAxis F j).proj_mask (adjoint C hc) (fun i => h' i.val)
    (tr K N) Matrix.trace_mul_comm (adjoint_trace C hc)
  have ht : ∀ x, x ∈ LinearMap.ker (T - P) := by
    apply signs_span F.τ F.τ_involution F.τ_commute
    intro s x hx
    rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
    have hs := on_one_mode F C hc hf hn hd j a B s (H x)
      (F.signs_mask (adjoint C hc) h' s x hx) ((adjoint C hc).mask_image x)
    unfold H readWeight at hs
    rw [measure_mask] at hs
    unfold T
    rw [oneRead_val,hs,inv_smul_smul₀ (by norm_num : (48:K) ≠ 0)]
    exact DFunLike.congr_fun hp x
  exact LinearMap.ext fun x => sub_eq_zero.mp
    (show T x-P x=0 from LinearMap.mem_ker.mp (ht x))

theorem once_exists (j : I) :
    ∃ B : TraceFrame F.Z (tr K N) 4, ∀ a : K,
      oneRead C hc B (F.E j) (F.ν j) a (weighted F C j a) =
      (eraseAxis F j).proj (tr K N) := by
  have h' := fun i => (adjoint_fixed C hc _).mpr (hf i)
  obtain ⟨B⟩ := (F.nine_center C hc h' hd hn).2.2
  exact ⟨B,fun a => one_read F C hc hf hn hd j a B⟩

end Forms

end
end KSFinal
