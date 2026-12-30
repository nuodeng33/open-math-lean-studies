import KSFullSingleLattice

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
open KSDeck (X R)
open KSKoszul
open KSUnary (equations first second)

variable (b : Bool) {U : KSDeck.System A} (T : Lift U)

def multiply (r : R) : Sec A →+ Sec A where
  toFun s := r • s
  map_zero' := smul_zero _
  map_add' := smul_add _

theorem regular : Regular (equations b) (Sec A) :=
  KSUnary.regularBack (KSDeck.coordinates (Module.finBasis ℂ A))
    (KSUnary.regularPi (KSDeck.regularPair _ _ (KSUnary.differs b)) _)

theorem commuting (a : Δ) (x : Sec A) (i : KSDeck.I)
    (p : ∀ z, KSPlane.shift (project b a) z i = z i) :
    (action b T).move a (X i • x) = X i • (action b T).move a x := by
  apply Subtype.ext
  funext z
  rw [atInput]
  change (T.U _ _).symm (KSPlane.shift (project b a) z i • _) =
    z i • (T.U _ _).symm _
  rw [p,map_smul]

def system : KSUnary.Pair (Sec A) where
  toAction := action b T
  l := multiply (equations b).1
  r := multiply (equations b).2
  left a x := commuting b T a x (first b) fun z => (preserves _ _ z).1
  right a x := commuting b T a x (second b) fun z => (preserves _ _ z).2
  regular := by
    intro x y h
    obtain ⟨w,e,t⟩ := syzygy (regular (A:=A) b) x y h
    refine ⟨-w,?_,?_⟩
    · change -((equations b).2 • -w) = _
      rw [smul_neg,neg_neg,←e]
    change (equations b).1 • -w = _
    rw [smul_neg,←t]
  mono := (regular b).first

abbrev Lifted (F : V → A) :=
   {x : Arrow (system b T) // ∀ z, KSReframe.normal b z → x.a.val z=F z}

theorem available (F : V → A) (h : KSDeck.reg F)
    (e : ∀ a z, mark b a = 0 → KSReframe.normal b z →
      T.U a z (F z)=F (KSPlane.shift a z)) : Nonempty (Lifted b T F) := by
  let x : Sec A := ⟨F,h⟩
  have s : (system b T).extendsAt x := by
    intro a
    have p : ideal (equations b) (x - (action b T).move a x) := by
      apply (KSUnary.sectionIdeal _ _).mpr
      intro z k
      change F z - ((action b T).move a x).val z = 0
      rw [atInput]
      change F z - (T.U _ _).symm (F _) = 0
      rw [←e _ z (held b a) k,LinearEquiv.symm_apply_apply,sub_self]
    obtain ⟨v,w,u⟩ := p
    exact ⟨v,w,u.symm⟩
  obtain ⟨u,m⟩ := (system b T).solve x s
  exact ⟨⟨u,fun _ _ => by rw [m]⟩⟩

end
end KSSingle