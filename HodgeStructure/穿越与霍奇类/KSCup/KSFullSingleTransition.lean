import KSFullSingleTwelve

namespace KSSingle
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ labels pack)
open KSDeck (Γ V)
open KSSeed KSOuter

variable {E : Type} [AddCommGroup E]

def exchange (s t : Fin 6) (x : Four → E) :=
  KSPatch.split t (KSPatch.glue s x)

theorem unpacked (s t : Fin 6) (x : Four → E) :
    KSPatch.glue t (exchange s t x) = KSPatch.glue s x := by
  rw [exchange,KSPatch.glueSplit]

theorem natural {F : Type} [AddCommGroup F] (s t : Fin 6) (φ : E →+ F) (x : Four → E) :
    exchange s t (φ ∘ x) = φ ∘ exchange s t x := by
  have q : KSPatch.glue s (φ ∘ x) = φ ∘ KSPatch.glue s x := by
    apply KSDeck.inject s
    rw [KSPatch.splitGlue,KSPatch.natural,KSPatch.splitGlue]
  rw [exchange,exchange,q,KSPatch.natural]

theorem exchangeAdd (s t : Fin 6) (x y : Four → E) :
    exchange s t (x+y) = exchange s t x + exchange s t y := by
  have q : KSPatch.glue s (x+y) = KSPatch.glue s x + KSPatch.glue s y := by
    apply KSDeck.inject s
    rw [KSPatch.splitGlue,KSPatch.additive,KSPatch.splitGlue,KSPatch.splitGlue]
  rw [exchange,exchange,exchange,q,KSPatch.additive]

def transfer (s t : Fin 6) : Δ →+ Δ where
  toFun a := pack (exchange s t (labels a))
  map_zero' := by
    have p := exchangeAdd s t (0:Four → Period) 0
    rw [zero_add,left_eq_add] at p
    have k : KSPlane.labels 0 = 0 := by funext i;fin_cases i <;> rfl
    rw [k,p];rfl
  map_add' a b := by rw [KSPlane.plus,exchangeAdd];rfl

def move (s t : Fin 6) (z : V) :=
  KSPatch.unpack (exchange s t (KSPatch.arrange z))

theorem moveRegular (s t : Fin 6) : ContDiff ℂ ω (move s t) :=
  KSPatch.complexUnpack.comp ((KSPatch.complexSplit t).comp
    ((KSPatch.complexGlue s).comp KSPatch.complexArrange))

theorem transferAction (s t : Fin 6) (a : Δ) (z : V) :
    move s t (KSPlane.shift a z) = KSPlane.shift (transfer s t a) (move s t z) := by
  apply (Function.LeftInverse.injective KSPatch.unpackPackage)
  rw [KSPlane.translates,move,move,KSPatch.packageUnpack,KSPatch.packageUnpack,
    KSPlane.translates,exchangeAdd]
  change _ + exchange s t (KSDeck.holonomy ∘ labels a) =
    _ + KSDeck.holonomy ∘ labels (pack (exchange s t (labels a)))
  rw [natural,KSPlane.release]

def index (s t : Fin 6) : Δ →+ Δ :=
  (transfer s t).comp ((0 : Δ →+ Γ).prod (AddMonoidHom.snd Γ Γ))

theorem indexValue (s t : Fin 6) (a : Δ) : index s t a = transfer s t (0,a.2) := rfl

theorem moveShift (s t : Fin 6) (a : Δ) (z : V) :
    move s t (KSDeck.shift a.2 z) = KSPlane.shift (index s t a) (move s t z) := by
  rw [←KSPlane.tangential,transferAction,indexValue]

end
end KSSingle