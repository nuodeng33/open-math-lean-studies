import KSFinalAmbient

namespace KSFinal
noncomputable section

open Polynomial
namespace Forms

variable {K I N : Type*} [Field K] [DecidableEq I] [Fintype I] [Fintype N] [DecidableEq N]
    [Invertible (2:K)] [CharZero K] (F : Family K I (Square K N))
    (C : (Square K N)ˣ) (hc : C.val.transpose = -C.val)

/-- A known direction is included with an arbitrary scalar coefficient.
    The unmarked eight-dimensional target remains fixed. -/
def weighted (j : I) (a : K) := packet (eraseAxis F j) C + a • marked F C j

def readWeight (j : I) (a : K) : Module.End K (Square K N) :=
  measure C hc (weighted F C j a)

def solves (j : I) (a : K) (p : Polynomial K) : Prop :=
  aeval (readWeight F C hc j a) p * (adjoint C hc).mask = (eraseAxis F j).proj (tr K N)

omit [CharZero K] in
theorem measure_linear (x : Square K N) (w z : Fourth K N) (a : K) :
    measure C hc (w + a • z) x = measure C hc w x + a • measure C hc z x := by
  have h (y : Square K N) :
      contraction (w + a • z) y = contraction w y + a • contraction z y := by
    ext i j
    simp only [contraction,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,
      Pi.add_apply,Pi.smul_apply,Matrix.add_apply,Matrix.smul_apply,add_mul,
      smul_mul_assoc,Finset.sum_add_distrib,Finset.smul_sum]
  rw [measure_val,measure_val,measure_val,h,mul_add,mul_smul_comm,neg_add,smul_neg]

omit [CharZero K] [Invertible (2:K)] [Fintype I] [DecidableEq I] in
theorem marked_contract (j : I) (y : Square K N) :
    contraction (marked F C j) y = (F.ν j)⁻¹ • contraction (halfWedge (C.val * F.E j)) y := by
  ext a b
  simp only [marked, contraction,LinearMap.coe_mk,AddHom.coe_mk,
    Matrix.of_apply,Matrix.smul_apply,Pi.smul_apply,smul_mul_assoc,Finset.smul_sum]

variable (hf : ∀ i, (F.E i).transpose * C.val = C.val * F.E i)
    (hn : Fintype.card N = 32)
include hf hn

omit [Fintype I] [DecidableEq I] in
theorem marked_val (j : I) (x : Square K N) (hx : (adjoint C hc).ρ x = x) :
    measure C hc (marked F C j) x =
    (32:K) • axisLine F j x - (2:K) • (F.τ j x) := by
  have h1 : tr K N 1 = (32:K) := by
    change Matrix.trace (1:Square K N) = _
    rw [Matrix.trace_one,hn]
    norm_num
  rw [measure_val, (adjoint C hc).mask_fixed hx,marked_contract,mul_smul_comm, ← smul_neg,
      contracted_axis C hc _ _ ((adjoint_fixed C hc _).mpr (hf j)) hx, axisLine_apply,
      h1,smul_sub,smul_smul,smul_smul]
  have ht : F.τ j x = (F.ν j)⁻¹ • (F.E j * x * F.E j) := by
    change F.E j * (x * ((F.ν j)⁻¹ • F.E j)) = _
    rw [mul_smul_comm,mul_smul_comm,mul_assoc]
  rw [ht, smul_smul, smul_smul, mul_comm ((F.ν j)⁻¹) (2:K),mul_inv_rev,← mul_assoc (32:K),← mul_assoc (32:K),
    mul_inv_cancel₀ (by norm_num : (32:K) ≠ 0),one_mul]
  rfl

theorem weighted_formula (j : I) (a : K) (x : Square K N) (hx : (adjoint C hc).ρ x = x) :
    readWeight F C hc j a x = F.response (tr K N) x +
      (a-1) • ((32:K) • axisLine F j x - (2:K) • (F.τ j x)) := by
  have h1 : tr K N 1 = (32:ℕ) := by rw [← hn];exact Matrix.trace_one
  have hv : tr K N 1 ≠ 0 := by rw [h1];norm_num
  have h : weighted F C j a = packet F C + (a-1) • marked F C j := by
    rw [weighted, ← packet_restore F C j, sub_smul,one_smul]
    abel
  rw [readWeight,h,measure_linear,marked_val F C hc hf hn j x hx,
    observe_packet F C hc hf hv,mul_apply_eq_comp,(adjoint C hc).mask_fixed hx]

end Forms
end
end KSFinal
