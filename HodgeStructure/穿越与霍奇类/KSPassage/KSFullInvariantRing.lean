import KSFullInvariantAnalytic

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

def functions (Ω : Domain) : Subring (Ω → ℂ) where
  carrier := {f | analytic f}
  zero_mem' := holOfPull (k:=0) (KSSections.ring _).zero_mem
  one_mem' := holOfPull (k:=0) (KSSections.ring _).one_mem
  neg_mem' h := holOfPull (k:=0) ((KSSections.ring _).neg_mem (pullHol 0 h))
  add_mem' h t := holOfPull (k:=0) ((KSSections.ring _).add_mem (pullHol 0 h) (pullHol 0 t))
  mul_mem' h t := holOfPull (k:=0) ((KSSections.ring _).mul_mem (pullHol 0 h) (pullHol 0 t))

def includeAt (k : Fin 6) (Ω : Domain) : functions Ω →+* KSSections.ring (above k Ω) where
  toFun f := ⟨pull k f.val,pullHol k f.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem invariant (a : Δ) (x : above k Ω) (f : functions Ω) :
    (includeAt k Ω f).val (deck a x)=(includeAt k Ω f).val x :=
  congrArg f.val (same a x)

theorem realFunction (k : Fin 6) (Ω : Domain) : Function.Injective (includeAt k Ω) := by
  intro f g e
  apply Subtype.ext
  funext y
  obtain ⟨x,rfl⟩ := surjects k Ω y
  exact congrFun (congrArg Subtype.val e) x

def cut (h : Ω ≤ Ψ) : functions Ψ →+* functions Ω where
  toFun f := ⟨fun x => f.val ⟨x.val,h x.property⟩,holOfPull (k:=0)
    (KSSections.restrictScalar (upper 0 h) (includeAt 0 Ψ f)).property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem natural (h : Ω ≤ Ψ) (f : functions Ψ) (k : Fin 6) :
    KSSections.restrictScalar (upper k h) (includeAt k Ψ f)=includeAt k Ω (cut h f) := rfl

end
end KSInvariant