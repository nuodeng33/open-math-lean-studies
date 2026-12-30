import KSFullInvariantRing

namespace KSInvariant
open Filter Topology KSProjection
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSPlane (Δ shift)
open KSPatch (D W)
open KSOuter
open KSSections (Open)
open scoped Classical
variable {k : Fin 6} {Ω Ψ : Domain} {U : Open}

theorem recover {f : KSSections.ring (above k Ω)}
    (e : ∀ a x, f.val (deck a x)=f.val x) :
    ∃! g : functions Ω, includeAt k Ω g=f := by
  choose l u using surjects k Ω
  let g : Ω → ℂ := fun y => f.val (l y)
  have q : pull k g=f.val := by
    funext x
    obtain ⟨a,v,_⟩ := (free x (l (point k x))).mp (u _).symm
    exact (congrArg f.val v.symm).trans (e a x)
  refine ⟨⟨g,holOfPull (k:=k) (q.symm ▸ f.property)⟩,Subtype.ext q,?_⟩
  intro y t
  apply realFunction k Ω
  exact t.trans (Subtype.ext q).symm

def chartRing (h : Sheet k Ω U) : functions Ω →+* KSSections.ring U :=
  (KSSections.restrictScalar h.bound).comp (includeAt k Ω)

theorem chartInjective (h : Sheet k Ω U) : Function.Injective (chartRing h) := by
  intro f g m
  apply Subtype.ext
  funext y
  obtain ⟨z,p,e⟩ := h.full y.val y.property
  have a : point k (h.up ⟨z,p⟩)=y := Subtype.ext e
  rw [←a]
  exact congrFun (congrArg Subtype.val m) ⟨z,p⟩

theorem shifted (h : Sheet k Ω U) (a : Δ) (x : above k Ω) :
    h.coords (deck a x) = ((h.coords x).1+a,(h.coords x).2) := by
  apply (h.decompose _).unique (h.coordsEq _)
  have d : shift (h.coords x).1 (h.coords x).2.val=x.val :=
    congrArg Subtype.val (h.coordsEq x)
  apply Subtype.ext
  change shift ((h.coords x).1+a) (h.coords x).2.val=shift a x.val
  rw [KSPlane.shiftPlus,d]

end
end KSInvariant