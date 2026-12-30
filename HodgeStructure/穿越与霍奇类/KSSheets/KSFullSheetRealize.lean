import KSFullSheetComparison

namespace KSSheet
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ Lift shift shiftZero shiftPlus sector reset)
open KSDeck (Γ V Sec)
open KSSeed (Period displacement)
open KSSingle (coords project mark)

variable {A : Type} [AddCommGroup A] [Module ℂ A]
    {U : KSDeck.System A} (T : Lift U)

open KSSingle (transfer move feed action system Lifted)
open KSArrow (slotAt)
open KSUnary (Word Arrow pair)
variable [FiniteDimensional ℂ A]
variable {W : KSDeck.System A} (P : Lift W)
variable (s t : Fin 6) (b c : Bool)
    (h : slotAt s b = slotAt t c) (r : matchAll T s t P)

def compatible (F : V → A) :=
   ∀ a z, mark c a = 0 → KSReframe.normal c z →
      T.U a z (F z) = F (shift a z)

variable {F G : V → A}

theorem stays (x : Lifted c T F) (q : compatible T c F)
    (a : Δ) (z : V) (k : KSReframe.normal c z) :
    (((action c T).move a x.val.a).val z) = F z := by
  rw [KSSingle.atInput,x.property _ (KSSingle.moves c _ _ (KSSingle.held c a) k),
    ←q _ _ (KSSingle.held c a) k,LinearEquiv.symm_apply_apply]

def readout (q : compatible T c F) (e : ∀ z, F (move s t z)=G z) (x : Lifted c T F) :
    KSArrow.Realization W b G :=
  ⟨(transport T P s t b c h r).apply x.val,fun m z k =>
    (stays T c x q (transfer s t (m,0)) _ ((KSSingle.normalMove s t b c h z).mpr k)).trans (e z)⟩

def tracks (x : Lifted c T F) (y : KSArrow.Realization W b G) :=
  ∀ (i : Fin 4) (w : Word) (m : Γ) (z : V),
    P.U (m,0) z ((y.val.letter i w m).val z) =
      (raw T c x.val i (transfer s t ∘ w) (mark b (m,0))).val (move s t (sector m z))

theorem tracked (q : compatible T c F) (e : ∀ z, F (move s t z)=G z) (x : Lifted c T F) :
    tracks T P s t b c x (readout T P s t b c h r q e x) :=
  literal T P s t b c h r x.val

theorem exactTrack (x : Lifted c T F) (y u : KSArrow.Realization W b G)
    (k : tracks T P s t b c x y) (v : tracks T P s t b c x u)
    (i : Fin 4) (w : Word) : y.val.letter i w = u.val.letter i w := by
  funext m
  apply Subtype.ext
  funext z
  exact (P.U (m,0) z).injective ((k i w m z).trans (v i w m z).symm)

end
end KSSheet