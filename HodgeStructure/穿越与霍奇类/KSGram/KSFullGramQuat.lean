import KSFullGramWedge

namespace KSGram
open KSClifford Finset KSEnergy
open scoped Matrix
noncomputable section

variable {N : Type*} [Fintype N] [DecidableEq N]

structure Quaternion (A B D : Mat ℝ N) : Prop where
  a : symplectic A
  b : symplectic B
  d : symplectic D
  ba : B * A = -(A*B)
  da : D * A = A * D
  db : D * B = B * D

namespace Quaternion
variable {A B D : Mat ℝ N} (h : Quaternion A B D)
include h

theorem firstAverage : Average (basic A B) 4 := by
  have e := addAverage identityAverage h.a (commuteId _)
  have k := addAverage e h.b (commuteMore (commuteId _) (commuteAnti h.ba))
  norm_num at k
  exact k

theorem secondAverage : Average (plus D (basic A B)) 8 := by
  have k := addAverage h.firstAverage h.d
    (commuteMore (commuteMore (commuteId _) (commuteOrdinary h.da)) (commuteOrdinary h.db))
  norm_num at k
  exact k

theorem firstFixed (X : Mat ℝ N) :
    conjugate A (basic A B X) = basic A B X ∧ conjugate B (basic A B X) = basic A B X := by
  have k : A*B = -(B*A) := by rw [h.ba,neg_neg]
  exact ⟨stillFixed (fixedPlus h.a _ _) (commuteAnti k),fixedPlus h.b _ _⟩

theorem secondFixed (X : Mat ℝ N) :
    conjugate A (plus D (basic A B) X) = plus D (basic A B) X ∧
    conjugate B (plus D (basic A B) X) = plus D (basic A B) X := by
  have q := h.firstFixed X
  exact ⟨stillFixed q.1 (commuteOrdinary h.da.symm),stillFixed q.2 (commuteOrdinary h.db.symm)⟩

theorem productSkew : (B*A)ᵀ = -(B*A) := by
  rw [Matrix.transpose_mul,h.a.1,h.b.1,neg_mul_neg,h.ba,neg_neg]

theorem pairSymm :
    (D*A)ᵀ = D*A ∧ (D*B)ᵀ = D*B ∧ (D*(B*A))ᵀ = D*(B*A) := by
  refine ⟨?_,?_,?_⟩
  · rw [Matrix.transpose_mul,h.a.1,h.d.1,neg_mul_neg,h.da]
  · rw [Matrix.transpose_mul,h.b.1,h.d.1,neg_mul_neg,h.db]
  rw [Matrix.transpose_mul,h.productSkew,h.d.1,neg_mul_neg,Matrix.mul_assoc,←h.da,
    ←Matrix.mul_assoc,←h.db,Matrix.mul_assoc]

theorem firstMass (a b c d : N) :
    (∑ i, ∑ j, sq4 (basic A B (atom i j)) a b c d) =
      -16 * (sq4 A a b c d + sq4 B a b c d + sq4 (B*A) a b c d) := by
  rw [wedgeCov h.firstAverage,wedgeBasic,wedgeOdd _ h.a.1,wedgeOdd _ h.b.1,
    wedgeOdd _ h.productSkew]
  ring

theorem secondMass (a b c d : N) :
    (∑ i, ∑ j, sq4 (plus D (basic A B) (atom i j)) a b c d) =
      -32 * (sq4 A a b c d + sq4 B a b c d + sq4 (B*A) a b c d + sq4 D a b c d) := by
  obtain ⟨u,v,w⟩ := h.pairSymm
  rw [wedgeCov h.secondAverage,addRule,wedgeBasic,wedgeComp,wedgeOdd _ h.a.1,
    wedgeOdd _ h.b.1,wedgeOdd _ h.productSkew,wedgeOdd _ h.d.1,
    wedgeEven _ u,wedgeEven _ v,wedgeEven _ w]
  ring

theorem traceZero {X : Mat ℝ N} (z : conjugate B X = X) : (A * X).trace = 0 := by
  have c : conjugate B A = -A := by
    rw [conAct,h.ba,h.b.1,neg_mul_neg,Matrix.mul_assoc,h.b.2,mul_neg,mul_one]
  have e := conSymmetric B h.b.1 A X
  rw [c,z,inner,inner,Matrix.transpose_neg,h.a.1,neg_neg,neg_mul,Matrix.trace_neg] at e
  linarith

theorem primitiveOf {X : Mat ℝ N} (z : conjugate A X = X ∧ conjugate B X = X) :
    primitive A (-A) X :=
  ⟨z.1,by rw [neg_mul,Matrix.trace_neg,h.traceZero z.2,neg_zero]⟩

end Quaternion
end
end KSGram
