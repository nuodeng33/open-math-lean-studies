module

public import LogRank.ArcBase
public import LogRank.JetProjection

/-! One corrected slot is a single old slot minus a contracted pair of old slots. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {Z : Type} [Fintype Z] {d k n m s : ℕ}
    {f : Coef Z d} {X A L : ℝ} {G H K : Op Z d} {B : Bi Z d}


def probePair (H : Op Z d) : Bi Z d :=
  (cut Z d)ᵀ * kronecker H H

theorem read_stem_zero (G : Op Z d) (i : Key Z d) :
    (stem Z d * G) (empty Z d) i = 0 := by
  rw [stem,Matrix.mul_assoc,diagonal_mul]
  simp [present]

theorem read_bent_zero (B : Bi Z d) (G : Op Z d) (i : Key Z d) :
    (bent B * G) (empty Z d) i = 0 := by
  have hz (j : Key Z d) : stem Z d (empty Z d) j = 0 := by
    rw [stem,diagonal_mul]
    simp [present]
  have he (u : Duo Z d) : forked Z d (empty Z d) u = 0 := by
    simp [forked,Matrix.mul_apply,Fintype.sum_prod_type,cut_empty,Jet.one,ite_mul,hz]
  rw [bent,Matrix.sub_mul,Matrix.smul_mul,Matrix.sub_apply,read_stem_zero]
  simp [Matrix.mul_apply,he]

theorem bent_identity (hs : Gᵀ = G) (he : G * B = G * B * kronecker G G) :
    bent B * G = stem Z d * G -
      (1/2:ℝ) • (probePair (stem Z d * G) * (G*B)ᵀ) := by
  have hm : kronecker G G * (G*B)ᵀ = (G*B)ᵀ := by
    have hu := congrArg Matrix.transpose he.symm
    rw [transpose_mul] at hu
    rw [show (kronecker G G)ᵀ = kronecker Gᵀ Gᵀ from rfl,hs] at hu
    exact hu
  have hk : kronecker (stem Z d * G) (stem Z d * G) =
      kronecker (stem Z d) (stem Z d) * kronecker G G := by
    rw [Matrix.kronecker,Matrix.mul_kronecker_mul]
  rw [bent,Matrix.sub_mul,Matrix.smul_mul,probePair,hk,
    ← Matrix.mul_assoc,← forked,Matrix.mul_assoc (forked Z d) (kronecker G G),hm,
    transpose_mul,hs,Matrix.mul_assoc]

def testSlot {I : Type} (H : Matrix (Key Z d) I ℝ) (f z : Coef Z d) (i : I) : ℝ :=
  f ⬝ᵥ mix (H.col i) z

theorem testSlot_eq {I : Type} (H : Matrix (Key Z d) I ℝ) (f z : Coef Z d) :
    testSlot H f z = Hᵀ *ᵥ (fun a => slice f a ⬝ᵥ z) := by
  funext i
  rw [testSlot,mix,adjoint,transpose_transpose]
  simp only [dotProduct,Fintype.sum_prod_type,Moment.tens,mulVec,transpose_apply,
    slice,col,mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

theorem testSlot_pair (H : Op Z d) (f z : Coef Z d) (a : Duo Z d) :
    testSlot (probePair H) f z a =
      f ⬝ᵥ mix (H.col a.1) (mix (H.col a.2) z) := by
  rw [testSlot, ← mix_assoc]
  rfl

theorem testSlot_bent (hs : Gᵀ = G) (he : G * B = G * B * kronecker G G)
    (f z : Coef Z d) :
    testSlot (bent B * G) f z = testSlot (stem Z d * G) f z -
      (1/2:ℝ) • ((G * B) *ᵥ testSlot (probePair (stem Z d * G)) f z) := by
  rw [bent_identity hs he,testSlot_eq,testSlot_eq,testSlot_eq,transpose_sub,
    transpose_smul,transpose_mul (probePair _),transpose_transpose,sub_mulVec,smul_mulVec,← mulVec_mulVec]

end LogRank.Square.Fast.Arc
