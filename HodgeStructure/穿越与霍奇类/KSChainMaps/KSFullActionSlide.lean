import KSFullJoinAll

namespace KSAction
open KSUnary KSBar KSCap Finset
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ)
variable {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

variable (a : Δ) (f : M →+ N)

/-- Reindex a finite homogeneous simplex together with its
coefficient. The sign is opposite to the one in the cochain action. -/
def slide : KSBar.Group M →+ KSBar.Group N :=
  extend (fun n w => (atom n (addAll (-a) w)).comp f)

theorem onAtom (n : ℕ) (w : Word) (x : M) :
    slide a f (atom n w x) = atom n (addAll (-a) w) (f x) := by
  apply applied (fun j t => (atom j (addAll (-a) t)).comp f) _ n w x
  intro j s t e
  dsimp only
  rw [respects (M:=N) j (addAll (-a) s) (addAll (-a) t) (fun i h => congrArg (· + -a) (e i h))]

theorem slideZero : slide 0 (AddMonoidHom.id M) = AddMonoidHom.id _ := by
  apply determine
  intro n w x
  rw [onAtom,show addAll (-(0:Δ)) w = w by funext i; simp [addAll]]
  rfl

theorem slideTwice (b : Δ) (g : N →+ P) :
    (slide b g).comp (slide a f) = slide (a+b) (g.comp f) := by
  apply determine
  intro n w x
  have h : addAll (-b) (addAll (-a) w) = addAll (-(a+b)) w := by
    funext i
    simp [addAll,add_assoc]
    abel
  rw [AddMonoidHom.comp_apply,onAtom,onAtom,onAtom,h]
  rfl

theorem commute (x : KSBar.Group M) : boundary (slide a f x) = slide a f (boundary x) := by
  have u : boundary.comp (slide a f) = (slide a f).comp boundary := by
    apply determine
    intro n w x
    rw [AddMonoidHom.comp_apply,onAtom,AddMonoidHom.comp_apply]
    cases n with
    | zero => rw [boundaryZero,boundaryZero,map_zero]
    | succ n =>
      rw [boundarySucc,boundarySucc,map_sum]
      apply sum_congr rfl
      intro i _
      rw [map_zsmul,onAtom]
      rfl
  exact DFunLike.congr_fun u x

theorem overSlide (g : M →+ M) (r : N →+ N) (h : ∀ x, f (g x)=r (f x))
    (x : KSBar.Group M) :
    slide a f (over g x) = over r (slide a f x) := by
  have u : (slide a f).comp (over g) = (over r).comp (slide a f) := by
    apply determine
    intro n w x
    rw [AddMonoidHom.comp_apply,overAt,onAtom,h,AddMonoidHom.comp_apply,onAtom,overAt]
  exact DFunLike.congr_fun u x

end
end KSAction