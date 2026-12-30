import KSFullSingleRepresentation

namespace KSSingle
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ Lift)
open KSDeck (Γ Sec V Slot Data input slots)
open KSSeed
open KSLocal (Reflection)
open KSUnary (Arrow Action)
variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable [FiniteDimensional ℂ A]
open KSDeck (Key reversing)
open KSReframe (send slot)
open KSPlane (marked character Admissible admissible)

def low : Key →+ KSSeed.Pair := AddMonoidHom.fst _ _
def high : Key →+ KSSeed.Pair := low + KSDeck.holonomy.comp (AddMonoidHom.snd _ _)

theorem testKey (x y : Key) (a : low x = low y) (b : high x = high y) : x=y := by
  apply Prod.ext a
  change low x + displacement x.2 = low y + displacement y.2 at b
  rw [a] at b
  exact displacementInjective (add_left_cancel b)

def read {t : Slot} (h : marked t) (a : Δ) (z : V) : Key := (input t z,character h a)

theorem moved {t : Slot} (h : marked t) (a : Δ) (z : V) :
    high (read h a z) = input t (KSPlane.shift a z) := (KSPlane.value _ _ _).symm

def measured {v : KSLocal.Chart Slot} (h : Admissible v) (a : Δ) (z : V) :
    KSLocal.Chart Key :=
  ⟨read h.x a z,read h.w a z,read h.a a z,read h.b a z⟩

theorem lower (k : Fin 6) (a : Δ) (z : V) :
    send low (measured (admissible k) a z) = slot k z := rfl

theorem upper (k : Fin 6) (a : Δ) (z : V) :
    send high (measured (admissible k) a z) = slot k (KSPlane.shift a z) := by
  simp only [send,measured,moved];rfl

theorem mapped (e : Key →+ KSSeed.Pair) (v : KSLocal.Chart Key) (i : Fin 4) :
    e (v.h i) = (send e v).h i := by
  fin_cases i <;> simp [send,KSLocal.Chart.h]

theorem here (k : Fin 6) (b : Bool) (z : V) (h : KSReframe.normal b z) :
    (slot k z).h (KSArrow.slotAt k b) = 0 := by
  have p := KSReframe.parameter k z
  cases b
  · exact (congrArg KSLocal.Chart.x p).trans (Prod.ext h.1 h.2)
  exact (congrArg KSLocal.Chart.w p).trans (Prod.ext h.1 h.2)

theorem moves (b : Bool) (a : Δ) (z : V) (e : mark b a=0)
    (h : KSReframe.normal b z) : KSReframe.normal b (KSPlane.shift a z) := by
  have t := preserves b a z
  rw [(test b a).mpr e] at t
  rw [KSUnary.locus,t.1,t.2,←KSUnary.locus]
  exact h

theorem cut (k : Fin 6) (b : Bool) (a : Δ) (z : V) (e : mark b a=0)
    (h : KSReframe.normal b z) :
    (measured (admissible k) a z).h (KSArrow.slotAt k b) = 0 := by
  apply testKey
  · rw [mapped,lower,map_zero,here _ _ _ h]
  rw [mapped,upper,map_zero,here _ _ _ (moves _ _ _ e h)]

end
end KSSingle