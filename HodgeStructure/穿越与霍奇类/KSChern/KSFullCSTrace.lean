import KSFullCSBase

namespace KSChern
open KSFull KSClifford KSTorus Finset
open scoped Matrix Matrix.Norms.Operator ContDiff
noncomputable section

variable {N : Type*} [Fintype N] 

def bracket {R : Type*} [Ring R] (x y : R) : R := x*y-y*x

def tau (N : Type*) [Fintype N] : End N →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (𝕜:=ℝ) (E:=End N) (F':=ℝ)
  { toFun := fun M => -(M.trace.re)
    map_add' := by intro A B; rw [Matrix.trace_add,Complex.add_re,neg_add]
    map_smul' := by
      intro r M
      rw [Matrix.trace_smul,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
         Complex.ofReal_im,zero_mul,sub_zero,RingHom.id_apply,smul_eq_mul,mul_neg] }

def pair (X Y : End N) : ℝ := tau N (X*Y)

theorem tauAt (X : End N) : tau N X = -X.trace.re := rfl
theorem pairSwap (X Y : End N) : pair X Y = pair Y X := by
  rw [pair,pair,tauAt,tauAt,Matrix.trace_mul_comm]
theorem pairAdd (X Y Z : End N) : pair (X+Y) Z = pair X Z + pair Y Z := by
  rw [pair,pair,pair,add_mul,map_add]
theorem pairAdd' (X Y Z : End N) : pair X (Y+Z) = pair X Y + pair X Z := by
  rw [pair,pair,pair,mul_add,map_add]
theorem pairSub (X Y Z : End N) : pair (X-Y) Z = pair X Z - pair Y Z := by
  rw [pair,pair,pair,sub_mul,map_sub]
theorem pairSub' (X Y Z : End N) : pair X (Y-Z) = pair X Y - pair X Z := by
  rw [pair,pair,pair,mul_sub,map_sub]
theorem pairNeg (X Y : End N) : pair (-X) Y = -pair X Y := by
  rw [pair,pair,neg_mul,map_neg]
theorem pairNeg' (X Y : End N) : pair X (-Y) = -pair X Y := by
  rw [pair,pair,mul_neg,map_neg]
theorem pairScale (X Y : End N) (r : ℝ) : pair (r • X) Y = r * pair X Y := by
  rw [pair,pair,smul_mul_assoc,map_smul,smul_eq_mul]
theorem pairScale' (X Y : End N) (r : ℝ) : pair X (r • Y) = r * pair X Y := by
  rw [pair,pair,mul_smul_comm,map_smul,smul_eq_mul]

variable [DecidableEq N]

theorem invariant (A X Y : End N) : pair (bracket A X) Y + pair X (bracket A Y) = 0 := by
  have e : pair (A*X) Y = pair X (Y*A) := by
    rw [pair,pair,tauAt,tauAt,Matrix.mul_assoc,Matrix.trace_mul_comm A,Matrix.mul_assoc]
  have k : pair (X*A) Y = pair X (A*Y) := by rw [pair,pair,Matrix.mul_assoc]
  rw [bracket,bracket,pairSub,pairSub',e,k]
  abel

theorem smoothPair {a b : Values N} (f : ContDiff ℝ ∞ a) (g : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun x => pair (a x) (b x)) :=
  (tau N).contDiff.comp (f.mul g)

theorem ddPair {a b : Values N} (f : ContDiff ℝ ∞ a) (g : ContDiff ℝ ∞ b)
    (u x : V) : dd u (fun y => pair (a y) (b y)) x =
      pair (dd u a x) (b x) + pair (a x) (dd u b x) := by
  change dd u (fun y => tau N ((a*b) y)) x = _
  refine (congrFun (ddLinear (f:=a*b) (tau N) (f.mul g) u) x).trans ?_
  rw [ddMul _ f g,Pi.add_apply]
  exact (map_add (tau N) (a x * dd u b x) (dd u a x * b x)).trans (add_comm _ _)


end
end KSChern
