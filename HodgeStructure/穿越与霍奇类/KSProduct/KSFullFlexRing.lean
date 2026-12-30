import KSFullFlexSlice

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

def place := insert b (planeMap k p) (KSOuter.Atlas.project y)

abbrev Local (z : space) := ↥(TopCat.Presheaf.stalk analytic.obj z)

def toLocal {z : space} (h : z ∈ Ω) : functions Ω →+* Local z :=
  (TopCat.Presheaf.germ analytic.obj Ω z h).hom

theorem smaller {z : space} (e : Ω ≤ Ψ) (h : z ∈ Ω) (x : functions Ψ) :
    toLocal h (cut e x) = toLocal (e h) x :=
  TopCat.Presheaf.germ_res_apply analytic.obj (homOfLE e) z h x

theorem aroundHere (h : planeMap k p ∈ O) : place b k p y ∈ around b O := by
  change proj b (insert b (planeMap k p) (KSOuter.Atlas.project y)) ∈ O
  rwa [back]

def alongSide (h : planeMap k p ∈ O) :
    KSInvariant.functions O →+* Local (place b k p y) :=
  (toLocal (aroundHere b k p y h)).comp (fromSide b O)

theorem alongSmaller (h : planeMap k p ∈ O) (e : O ≤ L) (r : KSInvariant.functions L) :
    alongSide b k p y h (KSInvariant.cut e r) = alongSide b k p y (e h) r := by
  change toLocal _ (fromSide b O (KSInvariant.cut e r))=toLocal _ (fromSide b L r)
  rw [vary,smaller]

theorem universal :
    ∃! a : R p →+* Local (place b k p y),
      ∀ {U : Domain} (h : planeMap k p ∈ U) (r : KSInvariant.functions U),
        a (coefficient k h r)=alongSide b k p y h r :=
  KSStem.ringColimit k p (fun h => alongSide b k p y h)
    (fun e h => alongSmaller b k p y h e)

def value : R p →+* Local (place b k p y) :=
  Classical.choose (universal b k p y).exists

theorem atOpen (h : planeMap k p ∈ O) (r : KSInvariant.functions O) :
    value b k p y (coefficient k h r)=alongSide b k p y h r :=
  Classical.choose_spec (universal b k p y).exists h r

end
end KSFlex