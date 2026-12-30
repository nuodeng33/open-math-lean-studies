import KSFullCovLocal

namespace KSCov
open KSLocal KSKoszul
open scoped Matrix Kronecker Manifold ContDiff
noncomputable section

open KSSeed KSGerm Filter Topology
open scoped KSSeed

structure Coeff where
  fn : V → R2
  analytic : ContDiffAt ℂ ω (fun x => op (fn x)) 0

namespace Coeff

def mul (A B : Coeff) : Coeff where
  fn x := A.fn x * B.fn x
  analytic := by simp only [opMult];exact A.analytic.clm_comp B.analytic

theorem entries (A : Coeff) (i j : Fin 2) :
    good (fun x => A.fn x i j) := by
  apply KSGerm.chart
  have h := contDiffAt_pi.mp (A.analytic.clm_apply
    (contDiffAt_const (c:=Pi.single j (1:ℂ)))) i
  simpa only [opEval,Matrix.mulVec_single_one,Matrix.col_apply] using h

def read (A : Coeff) : PairBox (Fin 2) R := Matrix.of fun i j => KSGerm.mk (A.entries i j)

theorem mulRead (A B : Coeff) : (A.mul B).read = A.read * B.read := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  change KSGerm.mk ((A.mul B).entries i j) =
    KSGerm.mk (add (KSGerm.mul (A.entries i 0) (B.entries 0 j))
      (KSGerm.mul (A.entries i 1) (B.entries 1 j)))
  apply equal.mpr
  filter_upwards with x
  change (A.fn x * B.fn x) i j = A.fn x i 0 * B.fn x 0 j + A.fn x i 1 * B.fn x 1 j
  rw [Matrix.mul_apply,Fin.sum_univ_two]

theorem same {A B : Coeff} (e : A.fn =ᶠ[𝓝 0] B.fn) : A.read = B.read := by
  apply Matrix.ext
  intro i j
  exact (equal (a:=A.entries i j) (b:=B.entries i j)).mpr
    (e.mono fun x h => congrArg (fun M : R2 => M i j) h)

theorem trivial {A : Coeff} (e : ∀ᶠ x in 𝓝 (0:V), A.fn x = 1) : A.read = 1 := by
  apply Matrix.ext
  intro i j
  have k : KSGerm.mk (const ((1:R2) i j)) = (1:PairBox (Fin 2) R) i j := by
    by_cases h : i=j
    · subst j
      simp only [Matrix.one_apply_eq,mk_one]
    simp only [Matrix.one_apply_ne h,mk_zero]
  rw [←k]
  exact (equal (a:=A.entries i j) (b:=const _)).mpr
    (e.mono fun x h => congrArg (fun M : R2 => M i j) h)
end Coeff

end
end KSCov