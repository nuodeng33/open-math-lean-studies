import KSFullGramMass

namespace KSGram
open KSClifford Finset
open scoped Matrix
noncomputable section
variable {N : Type*} [Fintype N] [DecidableEq N] {A B D K L X Y : Mat ℝ N}

omit [DecidableEq N] in
theorem sharedSub (h : shared A B K L X) (t : shared A B K L Y) : shared A B K L (X - Y) := by
  obtain ⟨a,b,c,d,e⟩ := h
  obtain ⟨f,g,i,j,k⟩ := t
  simp only [shared,Matrix.transpose_sub,mul_sub,sub_mul,a,b,c,d,e,f,g,i,j,k,neg_sub_neg,neg_sub,
    and_self]

omit [DecidableEq N] in
theorem sharedScale (h : shared A B K L X) (t : ℝ) : shared A B K L (t • X) := by
  obtain ⟨a,b,c,d,e⟩ := h
  simp only [shared,Matrix.transpose_smul,mul_smul_comm,smul_mul_assoc,a,b,c,d,e,smul_neg,
    and_self]

namespace Window
variable (w : Window A B D K L)
include w

omit w in
theorem keepsAxis {P : Mat ℝ N} (q : symplectic P)
    (c : K*P=P*K) (t : L*P=P*L)
    (h : conjugate P (basic A B X) = basic A B X) :
    P*pairOp A B K L X = pairOp A B K L X*P := by
  apply ordinaryFrom q
  have h1 := kept (r:=1) (h.trans (one_smul ℝ _).symm) (commuteOrdinary c.symm)
  have h2 := kept h1 (commuteOrdinary t.symm)
  rw [one_smul] at h2
  exact h2

theorem pairShared (x : Xᵀ = -X) : shared A B K L (pairOp A B K L X) := by
  have s := w.center.firstFixed X
  refine ⟨w.pairAverage.skew X x,keepsAxis w.center.a w.k.a w.l.a s.1,
    keepsAxis w.center.b w.k.b w.l.b s.2,?_,?_⟩
  · apply oppositeFrom w.k.skew
    have t := minusFixed w.k.skew (basic A B) X
    have e := kept (r:=(-1:ℝ)) (t.trans (neg_one_smul ℝ _).symm) (commuteAnti (opposite w.anti))
    rw [neg_one_smul] at e
    exact e
  apply oppositeFrom w.l.skew
  exact minusFixed w.l.skew _ _

theorem coreShared (x : Xᵀ = -X) : shared A B K L (core A B D K L X) :=
  sharedSub (w.pairShared x) (sharedScale w.own _)

end Window
end
end KSGram
