import KSFullSheetRealize

namespace KSSheet
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ Lift shift shiftZero shiftPlus sector reset)
open KSDeck (Γ V Sec)
open KSSeed (Period displacement)
open KSSingle (coords project mark)

open KSUnary

def triple (a b : Δ) : Word := fun n => if n=0 then 0 else if n=1 then a else a+b

theorem recovers {M : Type} [AddCommGroup M] {E : Pair M} (x : Arrow E) (a b : Δ) :
  x.letter 3 (triple a b)=x.a ∧ x.letter 1 (triple a b)=x.b a ∧
  x.letter 2 (triple a b)=x.c a ∧ x.letter 0 (triple a b)=x.d a b := by
  simp [Arrow.letter,triple,Action.high,Action.middle,Action.low,Action.identity]

theorem cochainExt {M : Type} [AddCommGroup M] {E : Pair M} (x y : Arrow E)
    (h : ∀ i s, x.letter i s = y.letter i s) : x=y := by
  have p : x.a=y.a := by
    rw [←(recovers x 0 0).1,h,(recovers y 0 0).1]
  have q : x.b=y.b := by
    funext a
    rw [←(recovers x a 0).2.1,h,(recovers y a 0).2.1]
  have r : x.c=y.c := by
    funext a
    rw [←(recovers x a 0).2.2.1,h,(recovers y a 0).2.2.1]
  have u : x.d=y.d := by
    funext a b
    rw [←(recovers x a b).2.2.2,h,(recovers y a b).2.2.2]
  cases x
  cases y
  exact (Arrow.mk.injEq ..).mpr ⟨p,q,r,u⟩

variable {A : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
  {U W : KSDeck.System A} {T : Lift U} {P : Lift W}
  {F G : V → A} {s t : Fin 6} {b c : Bool}
  {x : KSSingle.Lifted c T F} {y u : KSArrow.Realization W b G}

theorem forces (a : tracks T P s t b c x y) (d : tracks T P s t b c x u) :
    y=u :=
  Subtype.ext (cochainExt _ _ (exactTrack _ _ _ _ _ _ _ _ _ a d))

theorem decided (h : KSArrow.slotAt s b = KSArrow.slotAt t c) (r : matchAll T s t P)
    (q : compatible T c F) (e : ∀ z, F (KSSingle.move s t z)=G z) :
    ∃! y : KSArrow.Realization W b G, tracks T P s t b c x y :=
  ⟨readout T P s t b c h r q e x,tracked T P s t b c h r q e x,
    fun _ k => forces k (tracked _ _ _ _ _ _ h r q e x)⟩

end
end KSSheet