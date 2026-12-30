import KSFullGramCenter

namespace KSGram
open KSClifford Finset
open scoped Matrix
noncomputable section
variable {N : Type*} [Fintype N] [DecidableEq N]

def minus (K : Mat ℝ N) (P : Op N) := P - (conjugate K).comp P

theorem minusApply (K : Mat ℝ N) (P : Op N) (X : Mat ℝ N) :
    minus K P X = P X - conjugate K (P X) := rfl

theorem subtractAverage {K : Mat ℝ N} {P : Op N} {r : ℝ}
    (g : Average P r) (h : symplectic K) (e : commute (conjugate K) P) :
    Average (minus K P) (2*r) := by
  have k (B C D : Mat ℝ N) : inner (B-C) D = inner B D - inner C D := by
    rw [inner,Matrix.transpose_sub,sub_mul,Matrix.trace_sub,inner,inner]
  refine ⟨?_,?_,?_⟩
  · intro X Y
    have r (U V W : Mat ℝ N) : inner U (V-W) = inner U V - inner U W := by
      rw [innerComm,k,innerComm V U,innerComm W U]
    rw [minusApply,minusApply,k,r,g.selfAdjoint,conSymmetric K h.1,
       g.selfAdjoint,←e _]
  · intro X hx
    rw [minusApply,Matrix.transpose_sub,g.skew _ hx,conSkew _ _ (g.skew _ hx),neg_sub_neg,neg_sub]
  intro X
  have b : P (minus K P X) = r • minus K P X := by
    rw [minusApply,map_sub,←e _,g.square,map_smul,smul_sub]
  have c : conjugate K (minus K P X) = -minus K P X := by
    rw [minusApply,map_sub,involution h,neg_sub]
  rw [minusApply,b,map_smul,c,smul_neg,sub_neg_eq_add,mul_smul,two_smul]

theorem commuteLess {A : Mat ℝ N} {P Q : Op N} (h : commute Q P)
    (e : commute Q (conjugate A)) : commute Q (minus A P) := by
  intro X
  rw [minusApply,minusApply,map_sub,e _,h _]

theorem minusFixed {A : Mat ℝ N} (h : symplectic A) (P : Op N) (X : Mat ℝ N) :
    conjugate A (minus A P X) = -minus A P X := by
  rw [minusApply,map_sub,involution h,neg_sub]

theorem kept {A B X : Mat ℝ N} {P : Op N} {r : ℝ} (h : conjugate B (P X) = r • P X)
    (e : commute (conjugate B) (conjugate A)) :
    conjugate B (minus A P X) = r • minus A P X := by
  rw [minusApply,map_sub,e _,h,map_smul,smul_sub]

theorem signedRule (K : Mat ℝ N) (P : Op N) (a b c d : N) :
    alternate (minus K P) a b c d = alternate P a b c d -
      alternate ((conjugate K).comp P) a b c d := by
  simp only [alternate,minusApply,LinearMap.comp_apply,Matrix.sub_apply]
  abel

theorem signedUnder (M K : Mat ℝ N) (P : Op N) (a b c d : N) :
    alternate ((conjugate M).comp (minus K P)) a b c d =
      alternate ((conjugate M).comp P) a b c d -
      alternate ((conjugate (M*K)).comp P) a b c d := by
  simp only [alternate,LinearMap.comp_apply,minusApply,map_sub,compose,Matrix.sub_apply]
  abel

theorem conByCommutator {A B : Mat ℝ N} (h : symplectic A)
    (e : A*B = B*A) : conjugate A B = B := by
  rw [conAct,h.1,e,mul_neg,Matrix.mul_assoc,h.2,mul_neg,mul_one,neg_neg]

theorem conByAnti {A B : Mat ℝ N} (h : symplectic A)
    (e : A*B = -(B*A)) : conjugate A B = -B := by
  rw [conAct,h.1,e,neg_mul_neg,Matrix.mul_assoc,h.2,mul_neg,mul_one]

end
end KSGram
