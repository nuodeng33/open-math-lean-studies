import KSFullFlexRing

namespace KSFlex
open CategoryTheory Opposite Filter Topology KSOctet
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPatch (D W)
open KSProjection (Domain)
open KSDeck (V planeMap)
open KSStem (coefficient)
open KSPin (R)
open scoped Classical
variable (b : Bool) {Ω Ψ : Opened} {O L : Domain}
variable (k : Fin 6) (p : V) (y : W)

theorem squeeze (Ω : Opened) : Ω ≤ around b (side b Ω) :=
  fun x h => show proj b x ∈ side b Ω from ⟨x,h,rfl⟩

theorem restrictSide (Ω : Opened) (f : KSInvariant.functions (side b Ω)) :
    cut (squeeze b Ω) (fromSide b _ f) = includeAt b Ω f := rfl

theorem live (h : place b k p y ∈ Ω) : planeMap k p ∈ side b Ω :=
  ⟨place b k p y,h,back b _ _⟩

theorem natural (h : place b k p y ∈ Ω) (f : KSInvariant.functions (side b Ω)) :
    value b k p y (coefficient k (live b k p y h) f) =
      toLocal h (includeAt b Ω f) := by
  rw [atOpen,← restrictSide,smaller]
  rfl

def atSlice (h : place b k p y ∈ Ω) : functions Ω →+* R p :=
  (coefficient k (Ω:=slice b y Ω) (p:=p) h).comp (along b y Ω)

theorem atSliceRes (h : place b k p y ∈ Ω) (e : Ω ≤ Ψ) (x : functions Ψ) :
    atSlice b k p y h (cut e x)=atSlice b k p y (e h) x :=
  KSStem.scalarRestrict k (thin b e y) h (along b y Ψ x)

theorem over (Ω : Opened) : slice b y Ω ≤ side b Ω := by
  intro z t
  exact ⟨insert b z (KSOuter.Atlas.project y),t,back b _ _⟩

theorem recovers (Ω : Opened) (f : KSInvariant.functions (side b Ω)) :
    along b y Ω (includeAt b Ω f)=KSInvariant.cut (over b y Ω) f := by
  apply Subtype.ext
  funext x
  exact congrArg f.val (Subtype.ext (back b _ _))

theorem atSliceLive (h : place b k p y ∈ Ω) (f : KSInvariant.functions (side b Ω)) :
    atSlice b k p y h (includeAt b Ω f)=coefficient k (live b k p y h) f := by
  change coefficient k (Ω:=slice b y Ω) (p:=p) h (along b y Ω (includeAt b Ω f))=_
  rw [recovers]
  exact KSStem.scalarRestrict k _ _ _

end
end KSFlex