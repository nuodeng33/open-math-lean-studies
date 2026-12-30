import KSFullPullForm

namespace KSTorus
open KSClifford KSFull Finset
open scoped Matrix Manifold ContDiff
noncomputable section

def unitCoord (i : C) : C → ℤ := fun j => if i=j then 1 else 0

theorem integralFour (a b c d : C → ℤ) :
    ∃ n : ℤ, read₄ (zL ℝ) (lattice a) (lattice b) (lattice c) (lattice d) = n := by
  refine ⟨∑ i, ∑ j, ∑ k, ∑ l, a i * b j * c k * d l * lift4 transformed i j k l,?_⟩
  simp [read₄,zL,lattice]

theorem unitRead {N : Type*} [Fintype N] [DecidableEq N] (w : N → ℝ) (i : N) :
    (∑ j, (if i=j then 1 else 0 : ℝ) * w j) = w i := by simp

theorem onCoordinates (q : KSClifford.Tensor ℝ C) (a b c d : C) :
    read₄ q (lattice (unitCoord a)) (lattice (unitCoord b))
       (lattice (unitCoord c)) (lattice (unitCoord d)) = q a b c d := by
  simp [read₄,lattice,unitCoord,ite_mul,mul_ite]

set_option maxHeartbeats 600000 in
theorem firstEntry : zL ℝ 0 1 2 3 = -33792 := by
  have k : -5632 * omega (letter 0) (letter 1) (letter 2) (letter 3) -
      1536 * square (qform h3) (letter 0) (letter 1) (letter 2) (letter 3) = -33792 := by
    decide +kernel
  rw [zL,transformedEq,lift4,closedForm,k]
  norm_num

namespace Mark
variable (P : M32)

def loopVector (x : T C) (v : C → ℤ) : P.TV x := (P.trivial x).symm (P.home (lattice v))

theorem loopClosed (x : T C) (v : C → ℤ) :
    P.exp (P.trivial x (P.loopVector x v)) = 0 := by
  rw [loopVector,ContinuousLinearEquiv.apply_symm_apply,P.expHome,kernelProj]
  exact ⟨v,rfl⟩

theorem loopRead (x : T C) (v : Fin 4 → C → ℤ) :
    P.formAt x (fun i => P.loopVector x (v i)) =
      read₄ (zL ℝ) (lattice (v 0)) (lattice (v 1)) (lattice (v 2)) (lattice (v 3)) := by
  rw [P.formAtValue]
  simp only [quartic,four,loopVector,ContinuousLinearEquiv.apply_symm_apply,Homeomorph.symm_apply_apply]

theorem latticeValues (x : T C) (v : Fin 4 → P.TV x)
    (h : ∀ i, P.exp (P.trivial x (v i)) = 0) :
    ∃ n : ℤ, P.formAt x v = n := by
  have u (i : Fin 4) := (kernelProj (P.home.symm (P.trivial x (v i)))).mp (h i)
  choose a ha using u
  rw [P.formAtValue,quartic,four,←ha,←ha,←ha,←ha]
  exact integralFour _ _ _ _

theorem actualValue (x : T C) :
    P.formAt x (fun i => P.loopVector x (unitCoord (Fin.castLE (by decide : 4 ≤ 32) i))) =
      -33792 := by
  rw [P.loopRead,onCoordinates]
  exact firstEntry

theorem neverZero (x : T C) : P.formAt x ≠ 0 := by
  intro e
  have h := P.actualValue x
  rw [e] at h
  change (0:ℝ) = -33792 at h
  norm_num at h

end Mark
end
end KSTorus
