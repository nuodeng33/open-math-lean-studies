import EulerMap481

/-! The total space of the actual perpendicular bundle and the pullback
of the orientation cover. The relative subspace removes its zero section. -/
namespace MultiplicationBudget.DropUnion.Twisted481.Euler
open CategoryTheory CategoryTheory.Limits HomologicalComplex
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

abbrev Total := {v : Plane × E32 // matVec33 v.1.val v.2 = 0}

abbrev OrientedTotal := {w : Total × SheetSpace // w.1.val.1 = basePlane w.2}

def forgetTotal : TopCat.of OrientedTotal ⟶ TopCat.of Total :=
  TopCat.ofHom ⟨fun w => w.val.1,continuous_subtypeVal.fst⟩

def offZero : Set (TopCat.of Total) := {v | v.val.2 ≠ 0}
def orientedOff : Set (TopCat.of OrientedTotal) := forgetTotal ⁻¹' offZero

def overTotal : TopPair.ofSubset orientedOff ⟶ TopPair.ofSubset offZero :=
  TopPair.ofSubsetMap forgetTotal (fun _ h => h)

abbrev total25 : ModuleCat.{0} ℤ :=
  Opposite.unop ((signComplex overTotal).homology 25)

theorem two_over_total (v : Total) :
    ∃ z w : OrientedTotal, z ≠ w ∧ ∀ y, forgetTotal y = v ↔ y=z ∨ y=w := by
  obtain ⟨a,b,h,all⟩ := basePlane_exactly_two v.val.1
  refine ⟨⟨(v,a),((all a).mpr (Or.inl rfl)).symm⟩,
    ⟨(v,b),((all b).mpr (Or.inr rfl)).symm⟩,?_,?_⟩
  · exact fun e => h (congrArg (fun y : OrientedTotal => y.val.2) e)
  · rintro ⟨⟨u,c⟩,hc⟩
    change u.val.1 = basePlane c at hc
    constructor
    · intro hu
      change u = v at hu
      subst u
      rcases (all c).mp hc.symm with ha|hb
      · exact Or.inl (Subtype.ext (Prod.ext rfl ha))
      · exact Or.inr (Subtype.ext (Prod.ext rfl hb))
    · rintro (e|e)
      · exact congrArg forgetTotal e
      · exact congrArg forgetTotal e

structure RelativeSection where
  value : Plane → E32
  cont : Continuous value
  perp : ∀ x, matVec33 x.val (value x) = 0
  fixed : ∀ x ∈ lowerDrop, value x = e32

theorem top_nonzero : e32 ≠ 0 := by
  intro e
  have h := congrFun e (Fin.last 32)
  simp [e32,ebasis] at h

namespace RelativeSection

variable (s : RelativeSection)

def total : TopCat.of Plane ⟶ TopCat.of Total :=
  TopCat.ofHom ⟨fun x => ⟨(x,s.value x),s.perp x⟩,
    (continuous_id.prodMk s.cont).subtype_mk _⟩

def sheet : TopCat.of SheetSpace ⟶ TopCat.of OrientedTotal :=
  TopCat.ofHom ⟨fun w => ⟨(s.total (basePlane w),w),rfl⟩,
    ((s.total.hom.continuous.comp basePlane_continuous).prodMk continuous_id).subtype_mk _⟩

theorem fixed_nonzero (x : Plane) (hx : x ∈ lowerDrop) : s.value x ≠ 0 := by
  rw [s.fixed x hx]
  exact top_nonzero

def downstairs : TopPair.ofSubset lowerDrop ⟶ TopPair.ofSubset offZero :=
  TopPair.ofSubsetMap s.total (fun x hx => s.fixed_nonzero x hx)

def upstairsPair : TopPair.ofSubset upperDrop ⟶ TopPair.ofSubset orientedOff :=
  TopPair.ofSubsetMap s.sheet (fun x hx => s.fixed_nonzero (basePlane x) hx)

def onComplex : signComplex coverMap ⟶ signComplex overTotal :=
  induced coverMap overTotal s.upstairsPair s.downstairs rfl

def pullback : total25 →ₗ[ℤ] twisted25 :=
  (homologyMap s.onComplex 25).unop.hom

theorem vanishing (hn : ∀ x, s.value x ≠ 0) : s.pullback = 0 := by
  let f : TopCat.of SheetSpace ⟶ TopCat.of orientedOff :=
    TopCat.ofHom ⟨fun w => ⟨s.sheet w,hn (basePlane w)⟩,s.sheet.hom.continuous.subtype_mk _⟩
  have h : chains s.upstairsPair = 0 :=
    TopPair.singularChainComplexMap_eq_zero_of_fac s.upstairsPair coeff f rfl
  have h0 : s.onComplex = 0 := induced_zero coverMap overTotal s.upstairsPair s.downstairs rfl h
  rw [pullback,h0,homologyMap_zero,unop_zero]
  rfl

#print axioms pullback
#print axioms vanishing
end RelativeSection
#print axioms two_over_total
end
end MultiplicationBudget.DropUnion.Twisted481.Euler
