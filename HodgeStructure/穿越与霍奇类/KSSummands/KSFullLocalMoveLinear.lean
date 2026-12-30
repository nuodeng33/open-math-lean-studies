import KSFullLocalMoveOperator

namespace KSLocalMove
open CategoryTheory Filter Topology KSPin
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSRegular (Model simple each)
open KSLevel (Weight)
variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {S : Model M} {T : Model N} {A : Weight M} {B : Weight N}
    {p : V} {i j d : ℤ}
    {X : V → M →+ M} {Y : V → N →+ N}
    {F : V → M →+ N} {G : V → M →+ M}

variable (a : acts p S T A B d F) (e : i+d=j)

def result (x : piece p S A i) : piece p T B j :=
  mk (acts.apply a e (valid x))

theorem resultMk {f : V → M} (h : defined p S A i f) :
    result a e (mk h) = mk (acts.apply a e h) := by
  apply eq.mpr
  filter_upwards [same h] with z a
  exact congrArg (F z) a

def send : piece p S A i →ₗ[R p] piece p T B j where
  toFun := result a e
  map_add' x y := by
    obtain ⟨_,h,rfl⟩ := present x
    obtain ⟨_,t,rfl⟩ := present y
    rw [←added,resultMk,resultMk,resultMk,←added]
    apply eq.mpr
    exact Eventually.of_forall fun z => map_add (F z) _ _
  map_smul' r x := by
    obtain ⟨_,h,rfl⟩ := presents r
    obtain ⟨_,t,rfl⟩ := present x
    rw [←scaled,resultMk,resultMk,RingHom.id_apply,←scaled]
    apply eq.mpr
    exact Eventually.of_forall fun z => a.scalar z _ _

theorem sent {f : V → M} (h : defined p S A i f) :
    send a e (mk h) = mk (acts.apply a e h) := resultMk a e h

end
end KSLocalMove