import KSFullGramDelete

namespace KSGram
open KSClifford Finset
open scoped Matrix
noncomputable section
variable {N : Type*} [Fintype N] [DecidableEq N]

structure Negative (A B D K : Mat ℝ N) : Prop where
  skew : symplectic K
  a : K*A=A*K
  b : K*B=B*K
  d : K*D=-(D*K)

structure Window (A B D K L : Mat ℝ N) : Prop where
  center : Quaternion A B D
  dimension : inner D D = 32
  k : Negative A B D K
  l : Negative A B D L
  anti : L*K = -(K*L)

def pairOp (A B K L : Mat ℝ N) := minus L (minus K (basic A B))

def core (A B D K L : Mat ℝ N) := pairOp A B K L - rankOne D

def shared (A B K L X : Mat ℝ N) :=
  Xᵀ = -X ∧ A*X=X*A ∧ B*X=X*B ∧ K*X=-(X*K) ∧ L*X=-(X*L)

omit [DecidableEq N] in
theorem cmul {X A B : Mat ℝ N} (a : X*A=A*X) (b : X*B=B*X) :
    X*(A*B) = A*B*X := by rw [←Matrix.mul_assoc,a,Matrix.mul_assoc,b,Matrix.mul_assoc]

omit [DecidableEq N] in
theorem symmetricProduct {X Y : Mat ℝ N} (x : Xᵀ=-X) (y : Yᵀ=-Y) (e : X*Y=Y*X) :
    (X*Y)ᵀ = X*Y := by rw [Matrix.transpose_mul,x,y,neg_mul_neg,e]

theorem productSymplectic {X Y : Mat ℝ N} (x : symplectic X) (y : symplectic Y)
    (e : X*Y=-(Y*X)) : symplectic (X*Y) := by
  constructor
  · rw [Matrix.transpose_mul,x.1,y.1,neg_mul_neg,e,neg_neg]
  have k : Y * X = -(X*Y) := by rw [e,neg_neg]
  rw [Matrix.mul_assoc,←Matrix.mul_assoc Y X,k,neg_mul,Matrix.mul_assoc,y.2,mul_neg X (1:_),mul_one,
    neg_neg,x.2]

omit [DecidableEq N] in
theorem opposite {X Y : Mat ℝ N} (e : X*Y=-(Y*X)) : Y*X=-(X*Y) := by rw [e,neg_neg]

theorem ordinaryFrom {A X : Mat ℝ N} (a : symplectic A) (h : conjugate A X = X) :
    A*X=X*A := by
  have e := congrArg (fun T => T * A) h
  rw [conAct,Matrix.mul_assoc,a.1,neg_mul,a.2,neg_neg,mul_one] at e
  exact e

theorem oppositeFrom {A X : Mat ℝ N} (a : symplectic A) (h : conjugate A X = -X) :
    A*X=-(X*A) := by
  have e := congrArg (fun T => T * A) h
  rw [conAct,Matrix.mul_assoc,a.1,neg_mul,a.2,neg_neg,mul_one,neg_mul] at e
  exact e

namespace Window
variable {A B D K L : Mat ℝ N} (w : Window A B D K L)
include w

theorem pairAverage : Average (pairOp A B K L) 16 := by
  have x := subtractAverage w.center.firstAverage w.k.skew
    (commuteMore (commuteMore (commuteId _) (commuteOrdinary w.k.a)) (commuteOrdinary w.k.b))
  have y := subtractAverage x w.l.skew
    (commuteLess (commuteMore (commuteMore (commuteId _) (commuteOrdinary w.l.a))
      (commuteOrdinary w.l.b)) (commuteAnti w.anti))
  norm_num at y
  exact y

theorem own : shared A B K L D := ⟨w.center.d.1,w.center.da.symm,w.center.db.symm,w.k.d,w.l.d⟩

theorem pairEigen : pairOp A B K L D = (16:ℝ) • D := by
  have a := conByCommutator w.center.a w.center.da.symm
  have b := conByCommutator w.center.b w.center.db.symm
  have k := conByAnti w.k.skew w.k.d
  have l := conByAnti w.l.skew w.l.d
  simp only [pairOp,minusApply,basic,plusApply,LinearMap.id_apply,map_add,map_sub,
    map_neg,a,b,k,l]
  module

theorem coreAverage : Average (core A B D K L) 16 :=
  deleteAverage w.pairAverage w.center.d.1 w.dimension w.pairEigen

end Window
end
end KSGram
