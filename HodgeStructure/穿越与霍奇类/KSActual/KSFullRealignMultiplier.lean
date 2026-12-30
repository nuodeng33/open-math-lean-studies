import KSFullRealignFunctions

namespace KSRealign
open Filter Topology KSRegular KSTranslate
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSPlane (Δ shift)
open KSLevel (Weight)
open KSTurning (Twist)
open KSDown (Stage)
variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {S : Model M} {T : Model N} {A : Weight M} {B : Weight N}
    {X : V → M →+ M} {Y : V → N →+ N}
    {F : Transport M} {G : Transport N} {d i : ℤ}
    {u : V → M →+ N}

variable (L : Twist)

def twist (L : Twist) (F : Transport M) : Transport M :=
  fun a z => L.factor a z • F (L.map a) (L.axis.f z)

theorem value (a : Δ) (z : V) (x : M) :
    twist L F a z x=L.factor a z • F (L.map a) (L.axis.f z) x := rfl

theorem acts (v : Action F) (h : ∀ a, Morph S S (F a)) :
    Action (twist L F) := by
  constructor
  · intro z x
    rw [value,L.unit,one_smul,map_zero,v.start]
  intro a b z x
  rw [value,value,value,L.deck,L.law,map_add,v.comp,(h (L.map b)).scales,smul_smul]

theorem analytic (a : stable S) (h : ∀ v, Morph S S (F v)) (v : Δ) :
    Morph S S (twist L F v) := by
  constructor
  · intro z r x
    rw [value,value,(h _).scales,smul_comm]
  intro p x t
  exact S.scale (ofNice (KSDeck.nice.fromHol (L.hol v)) p)
    ((selected L.axis a a (h (L.map v))).sends t)

theorem inter (h : intertwines F G u)
    (m : ∀ z (r : ℂ) x, u z (r • x)=r • u z x) :
    intertwines (twist L F) (twist L G) (u ∘ L.axis.f) := by
  intro a z x
  rw [value,value,Function.comp_apply,Function.comp_apply,m,h _ _,L.deck]

theorem verified (a : stable S) (v : Valid S A X F) (b : KSSections.Complex S A X) :
    Valid S A (X ∘ L.axis.f) (twist L F) := by
  refine ⟨acts L v.data v.hol,analytic L a v.hol,?_,inter L v.chain b.analytic.scales⟩
  intro g z
  refine ⟨(analytic L a v.hol g).scales z,?_⟩
  intro j x c
  exact Submodule.smul_mem _ _ ((v.grade _ _).degree j x c)

theorem stage (a : stable S) (c : Stage S A X F) :
    Stage S A (X ∘ L.axis.f) (twist L F) :=
  ⟨complex L.axis a c.space,verified L a c.equiv c.space,c.slides⟩

theorem bundle (b : KSBundle.Bundle F) : KSBundle.Bundle (twist L F) :=
  ⟨acts L b.law b.hol,analytic L (finite M) b.hol⟩

end
end KSRealign