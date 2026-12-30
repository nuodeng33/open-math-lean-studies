import KSFullSingleArgument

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

variable (s t : Fin 6) (b c : Bool)
    {U W : KSDeck.System A} {T : Lift W}

def feed : Sec A →+ KSUnary.Coef A where
  toFun x := fun _ => ⟨fun z => x.val (move s t z),
    KSDeck.pre (KSDeck.analytic x) (moveRegular s t)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem aligns (h : KSArrow.slotAt s b=KSArrow.slotAt t c)
    (m : matchesFrame T s t U) (a : Δ) (x : Sec A) :
    feed s t ((action c T).move (index s t a) x) =
      (KSUnary.transport U.data).move a (feed s t x) := by
  funext _i
  apply Subtype.ext
  funext z
  change ((action c T).move (index s t a) x).val (move s t z) =
      (U.U a.2 z).symm (x.val (move s t (KSDeck.shift a.2 z)))
  rw [atInput,markIndex s t b c h,moveShift,m a z]

def pull (h : KSArrow.slotAt s b=KSArrow.slotAt t c) (m : matchesFrame T s t U) :
    Pull (system c T) (KSUnary.pair U.data b) where
  label := index s t
  term := feed s t
  agrees := aligns s t b c h m
  l := by
    intro x
    funext _i
    apply Subtype.ext
    funext z
    exact congrArg (fun w : ℂ => w • x.val (move s t z))
      (congrArg Prod.fst (coordsMove s t b c h z))
  r := by
    intro x
    funext _i
    apply Subtype.ext
    funext z
    exact congrArg (fun w : ℂ => w • x.val (move s t z))
      (congrArg Prod.snd (coordsMove s t b c h z))

def select (h : KSArrow.slotAt s b=KSArrow.slotAt t c) (m : matchesFrame T s t U)
    {F H : V → A} (e : ∀ z, F (move s t z)=H z) (x : Lifted c T F) :
    KSArrow.Realization U b H :=
  ⟨(pull s t b c h m).apply x.val,fun _ z p =>
    (x.property (move s t z) ((normalMove s t b c h z).mpr p)).trans (e z)⟩

theorem nonzero (h : KSArrow.slotAt s b=KSArrow.slotAt t c) (m : matchesFrame T s t U)
    {F H : V → A} (e : ∀ z, F (move s t z)=H z) (x : Lifted c T F)
    (p : (KSUnary.pair U.data b).nonzero (select s t b c h m e x).val.a) :
    (system c T).nonzero x.val.a := reflect (pull s t b c h m) p

end
end KSSingle