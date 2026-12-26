module

public import TR03.Compression
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A dimension-free bound for extending representative observations.
The exceptional signal rows only use one degree of freedom each. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
open Matrix Finset
variable {ι κ σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

structure Reads (K C : Sq ι) (H : Sq κ) (U : Matrix ι κ ℝ)
    (I : Finset ι) (L J : Finset κ) (D : Matrix κ I ℝ) (a : ℝ) : Prop where
  isom : Uᵀ * U = 1
  dec : K = U * H * Uᵀ + C
  sym : Cᵀ = C
  kill : C * U = 0
  cost : (principal C I - a • (Dᵀ * D)).PosSemidef
  touched : inc L * (inc L)ᵀ * D = D
  excess : ∃ R : Matrix J I ℝ, Uᵀ * inc I = D + inc J * R

namespace Reads
variable {K C : Sq ι} {H G : Sq κ} {U : Matrix ι κ ℝ}
    {I : Finset ι} {L J : Finset κ} {D : Matrix κ I ℝ} {a : ℝ}
    (h : Reads K C H U I L J D a)
include h

theorem orth_rest : (inc Lᶜ)ᵀ * D = 0 := by
  have hv := congrArg Matrix.transpose (inc_orth L)
  rw [transpose_mul,transpose_transpose,transpose_zero] at hv
  rw [← h.touched,← Matrix.mul_assoc,← Matrix.mul_assoc,hv,Matrix.zero_mul,Matrix.zero_mul]

theorem estimate (hK : K.PosDef) (hG : G.PosDef) (hg : G = H + a • (1 : Sq κ))
    (F : Matrix (↥(Lᶜ : Finset κ)) σ ℝ)
    (hfit : Uᵀ * inc I * (fit K I * (U * (inc Lᶜ * F))) =
      D * (fit K I * (U * (inc Lᶜ * F)))) :
    ((U * (inc Lᶜ * F))ᵀ * residual K I * (U * (inc Lᶜ * F)) + a • (Fᵀ*F) -
      Fᵀ * postBlock G L * F).PosSemidef := by
  let X := inc Lᶜ * F
  let Y := fit K I * (U * X)
  have hx : Xᵀ * D = 0 := by
    unfold X
    rw [transpose_mul,Matrix.mul_assoc,h.orth_rest,Matrix.mul_zero]
  have hu := loss_minimal hG L X ((inc L)ᵀ * D * Y)
  rw [← Matrix.mul_assoc (inc L) _ Y,← Matrix.mul_assoc (inc L) (inc L)ᵀ D,h.touched,core_loss hg X D Y hx] at hu
  have he : ((X - D * Y)ᵀ * H * (X - D * Y) + Yᵀ * principal C I * Y +
      a • (Xᵀ * X) - Xᵀ * residual G L * X).PosSemidef := by
    have hv := hu.add (psd_pull h.cost Y)
    rw [Matrix.mul_sub Yᵀ,Matrix.sub_mul] at hv
    convert hv using 1
    abel
  have hf : Xᵀ * X = Fᵀ * F := by
    unfold X
    rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (inc Lᶜ)ᵀ,inc_isometry,Matrix.one_mul]
  have hq : Xᵀ * residual G L * X = Fᵀ * postBlock G L * F := by
    unfold X postBlock
    rw [transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [hf,hq] at he
  rw [exact_loss hK,compressed_loss h.isom h.sym h.kill h.dec,hfit]
  exact he

theorem discard (hK : K.PosDef) (hG : G.PosDef) (hg : G = H + a • (1 : Sq κ))
    (ha : 0 ≤ a) :
    ∃ Q : Sq ↥(Lᶜ : Finset κ), Projection Q ∧ Q.trace ≤ J.card ∧
      ((1-Q) * postBlock G L).trace ≤ err K I + a*Lᶜ.card := by
  obtain ⟨R,hR⟩ := h.excess
  let T := U * inc Lᶜ
  obtain ⟨Q,hQ,he,ht⟩ := annihilator (R * (fit K I * T))
  rw [Fintype.card_coe] at ht
  refine ⟨Q,hQ,ht,?_⟩
  let P := 1-Q
  have hp : Projection P := hQ.compl
  have hz : R * (fit K I * (U * (inc Lᶜ * P))) = 0 := by
    unfold T at he
    simp only [Matrix.mul_assoc] at he
    exact he
  have hu := h.estimate hK hG hg P (by
    rw [hR,Matrix.add_mul,Matrix.mul_assoc (inc J) R,hz,Matrix.mul_zero,add_zero])
  have hv := hu.trace_nonneg
  rw [trace_sub,trace_add,trace_smul,smul_eq_mul,hp.symm,hp.idem,trace_mul_cycle P (postBlock G L) P,
    hp.idem,sub_nonneg] at hv
  have hT : Tᵀ * T = 1 := by
    unfold T
    rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᵀ,h.isom,Matrix.one_mul,inc_isometry]
  have he' : ((U * (inc Lᶜ * P))ᵀ * residual K I * (U * (inc Lᶜ * P))).trace ≤ err K I := by
    have hd := residual_psd hK I
    rw [← Matrix.mul_assoc U (inc Lᶜ) P]
    change ((T * P)ᵀ * residual K I * (T * P)).trace ≤ _
    have hx : (T * P)ᵀ * residual K I * (T * P) = P * (Tᵀ * residual K I * T) * P := by
      rw [transpose_mul,hp.symm]
      simp only [Matrix.mul_assoc]
    rw [hx,trace_mul_cycle,hp.idem]
    exact (projection_trace_le hp (psd_pull hd T)).trans (trace_contract hd hT)
  have hbound : P.trace ≤ Lᶜ.card := by
    have hn := hQ.psd.trace_nonneg
    unfold P
    rw [trace_sub,trace_one,Fintype.card_coe]
    exact sub_le_self _ hn
  exact hv.trans (add_le_add he' (mul_le_mul_of_nonneg_left hbound ha))

end Reads
end TR03
