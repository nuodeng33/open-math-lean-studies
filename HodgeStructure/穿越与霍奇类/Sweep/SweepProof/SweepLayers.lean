import SweepWidth
import SweepDescend

/-!
The first homology of an open fibre need not be a split representation.
We use its two weight pieces separately. Only a linear section of the
quotient map is used. It need not commute with the group action.
-/

namespace Sweep
variable {k B V U W H G : Type*} [Ring k] [Group B] [Group G]
    [AddCommGroup V] [AddCommGroup U] [AddCommGroup W] [AddCommGroup H]
    [Module k V] [Module k U] [Module k W] [Module k H]
    [DistribMulAction B V] [DistribMulAction B U] [DistribMulAction B W]
    [DistribMulAction B H]

structure Layers (k B U H W : Type*) [Ring k] [Group B]
    [AddCommGroup U] [AddCommGroup H] [AddCommGroup W]
    [Module k U] [Module k H] [Module k W] [DistribMulAction B U]
    [DistribMulAction B H] [DistribMulAction B W] where
  left : U →ₗ[k] H
  proj : H →ₗ[k] W
  lift : W →ₗ[k] H
  inclEq : Equivariant B left
  projEq : Equivariant B proj
  back : ∀ y, proj (lift y) = y
  exactAt : ∀ x, proj x = 0 → ∃ y, left y = x

variable (e : Layers k B U H W)

omit [DistribMulAction B V] in
theorem linearFactor (f : H →ₗ[k] V) (h : f.comp e.left = 0) (x : H) :
    f (e.lift (e.proj x)) = f x := by
  have hx : e.proj (e.lift (e.proj x) - x) = 0 := by
    rw [map_sub, e.back, sub_self]
  obtain ⟨y,hy⟩ := e.exactAt _ hx
  apply sub_eq_zero.mp
  rw [← map_sub, ← hy]
  change (f.comp e.left) y = 0
  rw [h]
  rfl

theorem quotientEq (f : H →ₗ[k] V) (hf : Equivariant B f)
    (h : f.comp e.left = 0) : Equivariant B (f.comp e.lift) := by
  intro b x
  have eq := linearFactor e f h (b • e.lift x)
  rw [e.projEq, e.back, hf] at eq
  exact eq

include e

theorem vanishing (a : Two k U) (b : Two k W) (t : Wide k V) (h : Irred k B V)
    (ha : StableParts a t B) (hb : StableParts b t B)
    (f : H →ₗ[k] V) (hf : Equivariant B f) : f = 0 := by
  have hz : f.comp e.left = 0 := noMap a t h ha _ (by
    intro g x
    rw [LinearMap.comp_apply, e.inclEq, hf]
    rfl)
  have hw := noMap b t h hb _ (quotientEq e f hf hz)
  apply LinearMap.ext
  intro x
  rw [← linearFactor e f hz x]
  change (f.comp e.lift) (e.proj x) = 0
  rw [hw]
  rfl

/-- External first-homology input. Every kernel map is obtained by
evaluating an equivariant linear map on the chosen lifts of its elements.
This is weaker than requiring that the lift itself be equivariant. -/
def Evaluation (r : G →* B) (k V : Type*) [Ring k] [AddCommGroup V]
    [Module k V] [DistribMulAction B V] [Module k H] (lift : G → H) : Prop :=
  ∀ d : G → V, KernelMap r d →
    ∃ f : H →ₗ[k] V, Equivariant B f ∧ ∀ x, r x = 1 → d x = f (lift x)

theorem noKernelMap (a : Two k U) (b : Two k W) (t : Wide k V) (h : Irred k B V)
    (ha : StableParts a t B) (hb : StableParts b t B) {r : G →* B}
    {lift : G → H} (he : Evaluation r k V lift) : NoIntertwiner r V := by
  intro d hd x hx
  obtain ⟨f,hf,hx'⟩ := he d hd
  rw [hx' x hx, vanishing e a b t h ha hb f hf]
  rfl

variable {F : Type*} [Group F] [MulAction G F] {i : F →* G}
    {r : G →* B} {u : F → V}

theorem sweep (a : Two k U) (b : Two k W) (t : Wide k V) (h : Irred k B V)
    (ha : StableParts a t B) (hb : StableParts b t B) {lift : G → H}
    (he : Evaluation r k V lift) (c : Crossed i) (hc : NoFix i r V)
    (hr : Function.Surjective r) (hu : Coc (r.comp i) u)
    (hi : ∀ g : G, ∃ w : V, Transport i r u g w) :
    ∃! d : B → V, Coc (MonoidHom.id B) d ∧ ∀ x, d (r (i x)) = u x :=
  factors c hc hr (noKernelMap e a b t h ha hb he) hu hi

end Sweep
