import KSFullBarCone

namespace KSBar
open KSUnary Finset
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ)
variable {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

theorem overComp (a : M →+ N) (b : N →+ P) (x : Group M) :
    over b (over a x) = over (b.comp a) x := by
  have k : (over b).comp (over a) = over (b.comp a) := by
    apply determine
    intro n w v
    rw [AddMonoidHom.comp_apply,overAt,overAt,overAt]
    rfl
  exact DFunLike.congr_fun k x

theorem overZero (x : Group M) : over (0 : M →+ N) x = 0 := by
  have k : over (0 : M →+ N) = 0 := by
    apply determine
    intro n w v
    rw [overAt,AddMonoidHom.zero_apply,map_zero,AddMonoidHom.zero_apply]
  rw [k,AddMonoidHom.zero_apply]

theorem overNeg (a : M →+ N) (x : Group M) : over (-a) x = -over a x := by
  have k : over (-a) = -over a := by
    apply determine
    intro n w v
    rw [overAt,AddMonoidHom.neg_apply,map_neg,AddMonoidHom.neg_apply,overAt]
  rw [k,AddMonoidHom.neg_apply]

theorem overId (x : Group M) : over (AddMonoidHom.id M) x=x := by
  have k : over (AddMonoidHom.id M) = AddMonoidHom.id _ := by
    apply determine
    intro n w v
    rw [overAt]
    rfl
  rw [k]
  rfl

theorem contractOver (a : M →+ N) (x : Group M) :
    contract (over a x) = over a (contract x) := by
  have k : contract.comp (over a) = (over a).comp contract := by
    apply determine
    intro n w v
    rw [AddMonoidHom.comp_apply,overAt,contractAt,AddMonoidHom.comp_apply,contractAt,overAt]
  exact DFunLike.congr_fun k x

end
end KSBar