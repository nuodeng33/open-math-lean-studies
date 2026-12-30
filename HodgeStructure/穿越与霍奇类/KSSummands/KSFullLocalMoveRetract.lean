import KSFullLocalMoveContract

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

theorem acts.combine {K : V → M →+ M} (a : acts p S S A A d G)
    (b : acts p S S A A d K) : acts p S S A A d (fun z => G z+K z) := by
  refine ⟨?_,?_⟩
  · intro z r x
    simp only [AddMonoidHom.add_apply,a.scalar,b.scalar,smul_add]
  intro i f q
  exact (a.ok i q).add (b.ok i q)

theorem contracts.retract (r : KSDeflate.Retract S A X T B Y)
    (w : contracts p T B Y) : contracts p S A X := by
  obtain ⟨L,a,c⟩ := w
  let R : V → M →+ M := fun z => r.ι.comp ((L z).comp r.π)
  have h : acts p S S A A (-1) R := by
    refine ⟨?_,?_⟩
    · intro z s x
      change r.ι (L z (r.π (s • x)))=s • r.ι (L z (r.π x))
      have t : r.π (s • x) = s • r.π x := r.forward.regular.scales z s x
      rw [t,a.scalar]
      exact r.backward.regular.scales z s _
    intro i f v
    have e := defined.apply r.forward v (add_zero i)
    have k := a.ok i e
    exact defined.apply r.backward k (add_zero _)
  refine ⟨_,(ofGlobal p r.homotopy).combine h,?_⟩
  filter_upwards [c] with z l
  intro x
  change X z (r.H x+r.ι (L z (r.π x))) + (r.H (X z x)+r.ι (L z (r.π (X z x))))=x
  rw [map_add,r.sec,r.pro,add_add_add_comm,r.cone,←map_add,l,sub_add_cancel]

end
end KSLocalMove