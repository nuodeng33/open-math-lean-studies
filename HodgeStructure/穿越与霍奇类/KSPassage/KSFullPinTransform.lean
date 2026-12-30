import KSFullPinRead

namespace KSPin
open Filter Topology KSRegular
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSLevel (Weight)
variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
    {S : Model M} {T : Model N} {U : Model P}
    {A : Weight M} {B : Weight N} {C : Weight P}
    {p : V} {i j d : ℤ}

variable {F : V → M →+ N} (u : KSSections.Map S T A B d F) (e : i+d=j)

def result (x : piece p S A i) : piece p T B j :=
  mk (defined.apply u (valid x) e)

theorem resultMk {f : V → M} (h : defined p S A i f) :
    result u e (mk h) = mk (defined.apply u h e) := by
  apply eq.mpr
  filter_upwards [same h] with z a
  exact congrArg (F z) a

def send (p : V) : piece p S A i →ₗ[R p] piece p T B j where
  toFun := result u e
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
    exact Eventually.of_forall fun z => u.regular.scales z _ _

theorem sent {f : V → M} (h : defined p S A i f) :
    send u e p (mk h) = mk (defined.apply u h e) := resultMk u e h

theorem valSend (x : piece p S A i) : value (send u e p x) = F p (value x) := by
  obtain ⟨_,h,rfl⟩ := present x
  rw [sent,valMk,valMk]

end
end KSPin