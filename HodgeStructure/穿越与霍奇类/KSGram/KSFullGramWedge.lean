import KSFullGramFilter

namespace KSGram
open KSClifford Finset
open scoped Matrix
noncomputable section

variable {N : Type*} [Fintype N] [DecidableEq N]

def alternate (P : Op N) (a b c d : N) :=
  P (atom c d) a b - P (atom b d) a c + P (atom b c) a d

theorem wedgeCov {P : Op N} {r : ℝ} (h : Average P r) (a b c d : N) :
    (∑ i, ∑ j, sq4 (P (atom i j)) a b c d) = 2*r * alternate P a b c d := by
  simp only [sq4,sum_add_distrib,sum_sub_distrib,covariance h,alternate,mul_add,mul_sub]

theorem wedgeEven (A : Mat ℝ N) (h : Aᵀ = A) (a b c d : N) :
    alternate (conjugate A) a b c d = 0 := by
  have w (i j : N) : A i j = A j i := congrFun (congrFun h j) i
  rw [alternate,conAtom,conAtom,conAtom,w c b,w d b,w d c]
  ring

theorem wedgeOdd (A : Mat ℝ N) (h : Aᵀ = -A) (a b c d : N) :
    alternate (conjugate A) a b c d = -2 * sq4 A a b c d := by
  have w (i j : N) : A i j = -A j i := congrFun (congrFun h j) i
  rw [alternate,conAtom,conAtom,conAtom,w c b,w d b,w d c,sq4]
  ring

theorem addRule (A : Mat ℝ N) (P : Op N) (a b c d : N) :
    alternate (plus A P) a b c d = alternate P a b c d +
      alternate ((conjugate A).comp P) a b c d := by
  simp only [alternate,plusApply,LinearMap.comp_apply,Matrix.add_apply]
  abel

theorem composedRule (M A : Mat ℝ N) (P : Op N) (a b c d : N) :
    alternate ((conjugate M).comp (plus A P)) a b c d =
      alternate ((conjugate M).comp P) a b c d +
      alternate ((conjugate (M*A)).comp P) a b c d := by
  simp only [alternate,LinearMap.comp_apply,plusApply,map_add,compose,Matrix.add_apply]
  abel

def basic (A B : Mat ℝ N) := plus B (plus A LinearMap.id)

theorem wedgeBasic (A B : Mat ℝ N) (a b c d : N) :
    alternate (basic A B) a b c d =
      alternate (conjugate A) a b c d + alternate (conjugate B) a b c d +
      alternate (conjugate (B*A)) a b c d := by
  have h : alternate (LinearMap.id : Op N) a b c d = 0 := by
    have l : (LinearMap.id : Op N) = conjugate 1 := LinearMap.ext fun X => (conIdentity X).symm
    rw [l,wedgeEven _ Matrix.transpose_one]
  rw [basic,addRule,addRule,composedRule,h,zero_add]
  change _ + (_ + _) = _ + _ + _
  rw [add_assoc]
  rfl

theorem wedgeComp (A B M : Mat ℝ N) (a b c d : N) :
    alternate ((conjugate M).comp (basic A B)) a b c d =
      alternate (conjugate M) a b c d + alternate (conjugate (M*A)) a b c d +
      (alternate (conjugate (M*B)) a b c d + alternate (conjugate (M*(B*A))) a b c d) := by
  rw [basic,composedRule,composedRule,composedRule,Matrix.mul_assoc]
  rfl

end
end KSGram
