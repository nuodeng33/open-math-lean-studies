import KSFullMorph

namespace KSTorus
open KSClifford Topology Filter
open scoped Matrix Manifold ContDiff
noncomputable section
variable {N : Type*} [Fintype N] [DecidableEq N]
namespace Mark

variable (P U : Mark N)

theorem chartDerivative {f : T N →+ T N} {M : P.Space →L[ℂ] U.Space}
    (h : ∀ z, f (P.exp z) = U.exp (M z)) (x : T N) :
    HasFDerivAt (fun z => U.chart (f x) (f ((P.chart x).symm z))) M (P.chart x x) := by
  let a := P.chart x x
  have e : U.exp (M a) = f x := by rw [←h,P.expHere]
  have m : U.exp (M a) ∈ (U.chart (f x)).source := by rw [e]; exact U.source _
  have t := U.transition m
  have k : HasFDerivAt (fun z => U.chart (f x) (U.exp (M a)) + (M z - M a)) M a :=
    (M.hasFDerivAt.sub_const _).const_add _
  rw [P.chartInverse]
  simp only [h]
  exact k.congr_of_eventuallyEq (M.continuous.continuousAt.eventually t)

theorem linearRead {Z : Mat ℤ N} (e : R (Q Z)*U.J = P.J*R (Q Z))
    (x : P.Space) : U.home.symm (P.linearLift U e x) =
      (R (Q Z))ᵀ *ᵥ P.home.symm x :=
  U.home.symm_apply_apply _

theorem oneForm {Z : Mat ℤ N} (e : R (Q Z)*U.J = P.J*R (Q Z))
    (w : N → ℝ) (z : P.Space) :
    w ⬝ᵥ U.home.symm (P.linearLift U e z) = ((R (Q Z)) *ᵥ w) ⬝ᵥ P.home.symm z := by
  rw [P.linearRead U e,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]

end Mark

/-- Z records pullback on invariant one-forms. Its transpose is
the real lift from P to U. Complex analyticity is with respect
to the two chart structures built from the period matrices. -/
structure Isogeny (P U : Mark N) (Z : Mat ℤ N) : Prop where
  analytic : ContMDiff 𝓘(ℂ,P.Space) 𝓘(ℂ,U.Space) ω (induce Z)
  surjective : Function.Surjective (induce Z)
  kernel : Set.Finite ((induce Z).ker : Set (T N))
  covering : IsCoveringMap (induce Z)
  lift : ∀ x, induce Z (proj x) = proj ((R (Q Z))ᵀ *ᵥ x)
  linear : R (Q Z) * U.J = P.J * R (Q Z)
  derivative : ∀ x, HasFDerivAt
      (fun z => U.chart (induce Z x) (induce Z ((P.chart x).symm z)))
      (P.linearLift U linear) (P.chart x x)
  read : ∀ w z, w ⬝ᵥ U.home.symm (P.linearLift U linear z) =
      ((R (Q Z)) *ᵥ w) ⬝ᵥ P.home.symm z

theorem isogeny {P U : Mark N} {Z W : Mat ℤ N} {n : ℕ} (h : 0 < n)
    (e : Z*W = (n:ℤ) • (1:Mat ℤ N)) (u : W*Z = (n:ℤ) • (1:Mat ℤ N))
    (c : R (Q Z) * U.J = P.J * R (Q Z)) : Isogeny P U Z :=
  ⟨P.induceAnalytic U c,onto h u,smallKernel h e,cover h e u,coordinates _,
    c,P.chartDerivative U (P.induceLift U c),P.oneForm U c⟩

theorem liftClear {A : Mat ℚ N} {Z : Mat ℤ N} {r : ℕ} (hz : Q Z = (r:ℚ) • A) :
    R (Q Z) = (r:ℝ) • R A := by
  rw [hz]
  ext i j
  simp [rentry]

theorem clearLinear {A : Mat ℚ N} {Z : Mat ℤ N} {r : ℕ} {P U : Mark N}
    (e : R A * U.J = P.J * R A) (hz : Q Z = (r:ℚ) • A) :
    R (Q Z) * U.J = P.J * R (Q Z) := by
  rw [liftClear hz,smul_mul_assoc,mul_smul_comm,e]

theorem inverseLinear {A B : Mat ℚ N} {P U : Mark N}
    (e : R A * U.J = P.J * R A) (i : A*B=1) (j : B*A=1) :
    R B * P.J = U.J * R B := by
  have u : R A * R B = 1 := by rw [R,R,←map_mul,i,map_one]
  have v : R B * R A = 1 := by rw [R,R,←map_mul,j,map_one]
  have k := congrArg (fun Y => R B * Y * R B) e
  rw [←Matrix.mul_assoc,v,one_mul,Matrix.mul_assoc,Matrix.mul_assoc,u,mul_one] at k
  exact k.symm

theorem polarPair {A : Mat ℚ N} (P U : Mark N)
    (h : IsUnit A) (c : R A * U.J = P.J * R A) :
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ ∃ Z W : Mat ℤ N, Q Z = (r:ℚ) • A ∧
      Isogeny P U Z ∧ Isogeny U P W ∧
      (∀ x, induce Z (induce W x) = (r*s) • x) ∧
      (∀ x, induce W (induce Z x) = (r*s) • x) := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨r,hr,Z,hz⟩ := integralClear u.val
  obtain ⟨s,hs,W,hw⟩ := integralClear u.inv
  have i := twiceClear u.val_inv hz hw
  have j := twiceClear u.inv_val hw hz
  rw [mul_comm s r] at j
  have z := clearLinear c hz
  have t := clearLinear (inverseLinear c u.val_inv u.inv_val) hw
  exact ⟨r,s,hr,hs,Z,W,hz,isogeny (mul_pos hr hs) i j z,isogeny (mul_pos hr hs) j i t,
     fun x => by rw [compose,j,scalarId],fun x => by rw [compose,i,scalarId]⟩

end
end KSTorus
