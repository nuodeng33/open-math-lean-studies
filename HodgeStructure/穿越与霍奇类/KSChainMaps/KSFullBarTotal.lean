import KSFullBarNatural

namespace KSBar
open KSUnary Finset
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ)
variable {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

structure Complex (M : Type) [AddCommGroup M] where
  d : M →+ M
  P : M →+ M
  zero : ∀ x, d (d x) = 0
  grade : ∀ x, P (P x) = x
  odd : ∀ x, P (d x) = -d (P x)

namespace Complex
variable (A : Complex M) (x : Group M)

def D : Group M →+ Group M := over A.d + boundary.comp (over A.P)
def cone : Group M →+ Group M := contract.comp (over A.P)

theorem naturalD : boundary (over A.d x) = over A.d (boundary x) :=
  DFunLike.congr_fun (natural A.d) x

theorem naturalP : boundary (over A.P x) = over A.P (boundary x) :=
  DFunLike.congr_fun (natural A.P) x

theorem zeroD : over A.d (over A.d x) = 0 := by
  rw [overComp,show A.d.comp A.d=0 from AddMonoidHom.ext A.zero,overZero]

theorem gradeP : over A.P (over A.P x) = x := by
  rw [overComp,show A.P.comp A.P = AddMonoidHom.id _ from AddMonoidHom.ext A.grade,overId]

theorem oddP : over A.P (over A.d x) = -over A.d (over A.P x) := by
  rw [overComp,show A.P.comp A.d = -(A.d.comp A.P) from AddMonoidHom.ext A.odd,
     overNeg,overComp]

theorem squareD : A.D (A.D x) = 0 := by
  have u : boundary (boundary x) = 0 := DFunLike.congr_fun square x
  simp only [D,AddMonoidHom.comp_apply,AddMonoidHom.add_apply,map_add]
  rw [A.zeroD,zero_add,A.oddP,map_neg,A.naturalD,←A.naturalP,
    A.gradeP,u,add_zero,neg_add_cancel]

theorem contraction : A.D (A.cone x) + A.cone (A.D x) = x - unit (augmentation x) := by
  have s : boundary (contract x) + contract (boundary x) = x - unit (augmentation x) :=
    DFunLike.congr_fun lifted x
  simp only [D,cone,AddMonoidHom.comp_apply,AddMonoidHom.add_apply,map_add]
  rw [←contractOver A.P,A.gradeP,A.oddP,map_neg,contractOver A.d,←A.naturalP,A.gradeP]
  abel_nf at s ⊢
  exact s

end Complex

end
end KSBar