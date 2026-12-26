import FourBoundaryClosure
import FourRawCompilerLink
import FourOutputCoordinates
import Mathlib.Algebra.Polynomial.Taylor
open Polynomial SignBudget MF01.General
namespace MF01.FourBoundary
noncomputable section
set_option maxHeartbeats 2000000
abbrev OutChart := NZ × ℝ × OutData

def centeredPoly (d : OutData) : Poly := polyVec (fun i : Fin 17 => expansion d i.val)
def outputEncode (x : OutChart) : Fin 17→ℝ :=
  coeffVec (C x.1.val * taylor x.2.1 (centeredPoly x.2.2))

theorem centeredPoly_coeff (d : OutData) (i : Fin 17) :
    (centeredPoly d).coeff i = expansion d i.val := coeff_polyVec _ i
theorem centeredPoly_degree (d : OutData) : (centeredPoly d).natDegree ≤ 16 := by
  unfold centeredPoly polyVec
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans (by simpa using Nat.le_of_lt_succ i.isLt)
theorem center_top (d : OutData) : (centeredPoly d).coeff 16=1 ∧ (centeredPoly d).coeff 15=0 := by
  exact ⟨(centeredPoly_coeff d 16).trans rfl,(centeredPoly_coeff d 15).trans rfl⟩

theorem outputEncode_top (x : OutChart) :
    outputEncode x 16=x.1.val ∧ outputEncode x 15=16*x.1.val*x.2.1 := by
  let l := x.1.val
  let a := x.2.1
  let P := centeredPoly x.2.2
  have h1 : (hasseDeriv 16 P).natDegree < 1 :=
    (natDegree_hasseDeriv_le P 16).trans_lt (by have hP : P.natDegree ≤ 16 := centeredPoly_degree x.2.2; omega)
  have h2 : (hasseDeriv 15 P).natDegree < 2 :=
    (natDegree_hasseDeriv_le P 15).trans_lt (by have hP : P.natDegree ≤ 16 := centeredPoly_degree x.2.2; omega)
  obtain ⟨h16,h15⟩ := center_top x.2.2
  change (C l*taylor a P).coeff 16=l ∧ (C l*taylor a P).coeff 15=16*l*a
  rw [coeff_C_mul,coeff_C_mul,taylor_coeff,taylor_coeff]
  change l*(hasseDeriv 16 P).eval a=l ∧ l*(hasseDeriv 15 P).eval a=16*l*a
  rw [eval_eq_sum_range' h1,eval_eq_sum_range' h2]
  norm_num [Finset.sum_range_succ,hasseDeriv_coeff, h16,h15,P,Nat.choose]
  ring

def recoverA (v : Fin 17→ℝ) : ℝ := v 15/(16*v 16)
def recoverCentered (v : Fin 17→ℝ) : ℕ→ℝ :=
  fun i => (C (v 16)⁻¹ * taylor (-recoverA v) (polyVec v)).coeff i

def outputDecodeFull (v : {v : Fin 17→ℝ // v 16≠0}) : OutChart :=
  (⟨v.val 16,v.property⟩,recoverA v.val,outputDecode (recoverCentered v.val))

theorem outputEncode_poly (x : OutChart) :
    polyVec (outputEncode x)=C x.1.val*taylor x.2.1 (centeredPoly x.2.2) := by
  unfold outputEncode coeffVec
  apply polyVec_coeff
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_taylor]; exact centeredPoly_degree _

theorem recoverA_encode (x : OutChart) : recoverA (outputEncode x)=x.2.1 := by
  unfold recoverA
  rw [(outputEncode_top x).1,(outputEncode_top x).2]
  field_simp [x.1.property]

theorem recoverCentered_encode (x : OutChart) (i : Fin 17) :
    recoverCentered (outputEncode x) i = expansion x.2.2 i.val := by
  unfold recoverCentered
  rw [(outputEncode_top x).1,recoverA_encode,outputEncode_poly]
  have h : C x.1.val⁻¹ * taylor (-x.2.1) (C x.1.val*taylor x.2.1 (centeredPoly x.2.2))
      = centeredPoly x.2.2 := by
    apply Polynomial.funext
    intro t
    simp [taylor_eval,x.1.property]
  rw [h]
  exact centeredPoly_coeff _ _

theorem recoverCentered_encode_all (x : OutChart) :
    recoverCentered (outputEncode x)=expansion x.2.2 := by
  funext i
  by_cases hi : i<17
  · exact recoverCentered_encode x ⟨i,hi⟩
  · have h : C x.1.val⁻¹ * taylor (-x.2.1) (C x.1.val*taylor x.2.1 (centeredPoly x.2.2))
        = centeredPoly x.2.2 := by
      apply Polynomial.funext; intro t
      simp [taylor_eval,x.1.property]
    unfold recoverCentered
    rw [(outputEncode_top x).1,recoverA_encode,outputEncode_poly,h]
    rw [coeff_eq_zero_of_natDegree_lt ((centeredPoly_degree _).trans_lt (by omega))]
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, i=k+17 := ⟨i-17,by omega⟩
    rfl

theorem outputDecodeFull_encode (x : OutChart) :
    outputDecodeFull ⟨outputEncode x,by rw [(outputEncode_top x).1]; exact x.1.property⟩=x := by
  apply Prod.ext
  · exact Subtype.ext (outputEncode_top x).1
  apply Prod.ext
  · exact recoverA_encode x
  · change outputDecode (recoverCentered (outputEncode x))=x.2.2
    rw [recoverCentered_encode_all,decode_expansion]

#print axioms outputDecodeFull_encode
end
end MF01.FourBoundary
