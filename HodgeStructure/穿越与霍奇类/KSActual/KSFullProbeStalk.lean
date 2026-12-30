import KSFullProbeVanish

namespace KSProbe
open CategoryTheory CategoryTheory.Limits KSDown KSSite KSValuation KSConductor
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSConvey (Ambient)

/-- The genuine exact functor from sheaf-derived objects to the derived category of
modules over the local holomorphic coefficient ring at the chosen lift. -/
scoped instance pointCategory (p : V) : HasDerivedCategory.{1} (KSJet.Cat p) :=
  HasDerivedCategory.standard (KSJet.Cat p)

scoped instance finiteLimits (k : Fin 6) (p : V) : PreservesFiniteLimits (atLift k p) :=
  KSValuation.limit k p

scoped instance finiteColimits (k : Fin 6) (p : V) : PreservesFiniteColimits (atLift k p) :=
  KSValuation.colimit k p

abbrev inspect (k : Fin 6) (p : V) : Ambient ⥤ DerivedCategory (KSJet.Cat p) :=
  (atLift k p).mapDerivedCategory

variable (k : Fin 6) (p : V) {X Y : Ambient} {d : ℤ}

def seen (f : ShiftedHom X Y d) := (inspect k p).map f ≠ 0

theorem source (f : ShiftedHom X Y d) (h : seen k p f) :
    ¬IsZero ((inspect k p).obj X) :=
  fun e => h (e.eq_of_src _ _)

theorem target (f : ShiftedHom X Y d) (h : seen k p f) :
    ¬IsZero ((inspect k p).obj Y) := by
  intro b
  have e := ((shiftFunctor _ d).map_isZero b).of_iso ((inspect k p).commShiftIso d |>.app Y)
  exact h (e.eq_of_tgt _ _)

theorem along {X' Y' : Ambient} (a : X ≅ X') (b : Y ≅ Y') (f : ShiftedHom X Y d) :
    seen k p (KSCarrier.changeAlong a b f) ↔ seen k p f := by
  unfold seen
  rw [KSCarrier.changeAlong,Functor.map_comp,Functor.map_comp]
  constructor
  · intro h e
    exact h (by rw [e,CategoryTheory.Limits.zero_comp,CategoryTheory.Limits.comp_zero])
  intro h e
  apply h
  rw [←cancel_mono ((inspect k p).map (b.hom⟦d⟧')),
    ←cancel_epi ((inspect k p).map a.inv),CategoryTheory.Limits.zero_comp,CategoryTheory.Limits.comp_zero]
  exact e

end
end KSProbe