import KSFullGramWindow

namespace KSGram
open KSClifford Finset
open scoped Matrix
noncomputable section
variable {N : Type*} [Fintype N] [DecidableEq N] {A B D K L : Mat ℝ N}

namespace Window
variable (w : Window A B D K L)
include w

theorem pairWedge (a b c d : N) :
    alternate (pairOp A B K L) a b c d =
      -2 * (sq4 A a b c d + sq4 B a b c d + sq4 (B*A) a b c d
        - sq4 K a b c d - sq4 L a b c d + sq4 (L*K) a b c d) := by
  have ev (T : Mat ℝ N) (ht : symplectic T) (ta : T*A=A*T) (tb : T*B=B*T) :
      alternate ((conjugate T).comp (basic A B)) a b c d = -2 * sq4 T a b c d := by
    rw [wedgeComp,wedgeOdd _ ht.1,wedgeEven _ (symmetricProduct ht.1 w.center.a.1 ta),
        wedgeEven _ (symmetricProduct ht.1 w.center.b.1 tb),
        wedgeEven _ (symmetricProduct ht.1 w.center.productSkew (cmul tb ta)),
        add_zero,add_zero,add_zero]
  have k : ∀ H, K*H=H*K → L*H=H*L → L*K*H=H*(L*K) :=
    fun _ t u => (cmul u.symm t.symm).symm
  rw [pairOp,signedRule,signedRule,signedUnder,
      ev K w.k.skew w.k.a w.k.b,ev L w.l.skew w.l.a w.l.b,
      ev (L*K) (productSymplectic w.l.skew w.k.skew w.anti)
        (k A w.k.a w.l.a) (k B w.k.b w.l.b),
      wedgeBasic,wedgeOdd _ w.center.a.1,wedgeOdd _ w.center.b.1,wedgeOdd _ w.center.productSkew]
  ring

theorem coreMass (a b c d : N) :
    (∑ i, ∑ j, sq4 (core A B D K L (atom i j)) a b c d) =
       -64 * (sq4 A a b c d + sq4 B a b c d + sq4 (B*A) a b c d -
         sq4 K a b c d - sq4 L a b c d + sq4 (L*K) a b c d) - 32 * sq4 D a b c d := by
  rw [wedgeCov w.coreAverage, core,diffWedge, oneWedge D w.center.d.1,w.pairWedge]
  ring

theorem sharedExtra : shared A B K L (L*K) := by
  refine ⟨(productSymplectic w.l.skew w.k.skew w.anti).1,
    cmul w.l.a.symm w.k.a.symm,cmul w.l.b.symm w.k.b.symm,?_,?_⟩
  · rw [←Matrix.mul_assoc,opposite w.anti,neg_mul]
  rw [Matrix.mul_assoc,w.anti,mul_neg]

end Window
end
end KSGram
