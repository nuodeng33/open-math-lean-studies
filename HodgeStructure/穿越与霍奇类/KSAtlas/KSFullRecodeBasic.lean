import KSFullAssemblyTables

namespace KSRecode
open KSUnary KSBar Finset
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ)
variable {M N X : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup X]
variable (Q : Δ →+ Δ)

def bar : KSBar.Group M →+ KSBar.Group M :=
  extend (fun n w => atom n (Q ∘ w))

theorem generator (n : ℕ) (w : Word) (x : M) :
    bar Q (atom n w x) = atom n (Q ∘ w) x := by
  apply applied (fun j s => atom j (Q ∘ s)) _ n w x
  exact fun j s t h => respects j _ _ (fun i e => congrArg Q (h i e))

theorem composition (R : Δ →+ Δ) :
    (bar R).comp (bar (M:=M) Q) = bar (R.comp Q) := by
  apply determine
  intro n w x
  rw [AddMonoidHom.comp_apply,generator,generator,generator]
  rfl

theorem identity : bar (M:=M) (AddMonoidHom.id _) = AddMonoidHom.id _ := by
  apply determine
  intro n w x
  rw [generator]
  rfl

theorem faceBar (x : KSBar.Group M) : boundary (bar Q x) = bar Q (boundary x) := by
  have e : boundary.comp (bar (M:=M) Q) = (bar Q).comp boundary := by
    apply determine
    intro n w v
    rw [AddMonoidHom.comp_apply,generator,AddMonoidHom.comp_apply]
    cases n with
    | zero => rw [boundaryZero,boundaryZero,map_zero]
    | succ n =>
      rw [boundarySucc,boundarySucc,map_sum]
      apply sum_congr rfl
      intro i _
      rw [map_zsmul,generator]
      rfl
  exact DFunLike.congr_fun e x

theorem overBar (f : M →+ N) (x : KSBar.Group M) : over f (bar Q x) = bar Q (over f x) := by
  have e : (over f).comp (bar Q) = (bar Q).comp (over f) := by
    apply determine
    intro n w v
    rw [AddMonoidHom.comp_apply,generator,overAt,AddMonoidHom.comp_apply,overAt,generator]
  exact DFunLike.congr_fun e x

end
end KSRecode