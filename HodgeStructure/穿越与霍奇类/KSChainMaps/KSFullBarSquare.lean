import KSFullBarFaces

namespace KSBar
open KSUnary Finset
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ)
variable {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

theorem boundaries (n : ℕ) (w : Word) (x : M) :
    boundary (boundary (atom n w x)) = 0 := by
  rcases n with _ | _ | n
  · rw [boundaryZero,map_zero]
  · rw [boundarySucc,map_sum]
    simp [map_zsmul,boundaryZero]
  rw [boundarySucc,map_sum]
  simp only [map_zsmul,boundarySucc,smul_sum]
  apply cancel (n:=n+2)
  intro i j h
  rw [twice h,KSDg.next,neg_smul,smul_comm]

theorem square : boundary.comp (boundary (M:=M)) = 0 :=
  determine (fun n w x => boundaries n w x)

def over (f : M →+ N) : Group M →+ Group N :=
  extend (fun n w => (atom n w).comp f)

theorem overAt (f : M →+ N) (n : ℕ) (w : Word) (x : M) :
    over f (atom n w x) = atom n w (f x) := by
  apply applied (fun k t => (atom k t).comp f) _ n w x
  intro k u v h
  exact congrArg (fun t : N →+ Group N => t.comp f) (respects _ _ _ h)

theorem natural (f : M →+ N) : boundary.comp (over f) = (over f).comp boundary := by
  apply determine
  intro n w x
  simp only [AddMonoidHom.comp_apply,overAt]
  cases n with
  | zero => rw [boundaryZero,boundaryZero,map_zero]
  | succ n =>
    rw [boundarySucc,boundarySucc,map_sum]
    simp only [map_zsmul,overAt]

end
end KSBar