import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-! Invariance on a subspace with explicitly recorded lost coordinates.
All geometric hypotheses are external. -/
namespace PairKernel

variable {K E I G : Type*} [Field K] [AddCommGroup E] [Module K E]

def Stable (T : G → E →ₗ[K] E) (B : Submodule K E) : Prop :=
  ∀ g : G, ∀ x ∈ B, T g x ∈ B

structure Old (K E I G : Type*) [Field K] [AddCommGroup E] [Module K E] where
  p : E →ₗ[K] (I → K)
  T : G → E →ₗ[K] E
  form : LinearMap.BilinForm K E
  symm : ∀ x y, form x y = form y x
  nd : ∀ x, (∀ y, form x y = 0) → x = 0
  iso : ∀ g x y, form (T g x) (T g y) = form x y
  inv : ∀ g x, p (T g x) = p x
  moves : ∃ x ∈ LinearMap.ker p, ∃ g, T g x ≠ x
  simple : ∀ M : Submodule K E, M ≤ LinearMap.ker p → Stable T M →
    M ≠ ⊥ → LinearMap.ker p ≤ M

variable (o : Old K E I G)

theorem keeps : Stable o.T (LinearMap.ker o.p) := by
  intro g x hx
  rw [LinearMap.mem_ker,o.inv]
  exact hx

theorem diff (g : G) (x : E) : o.T g x - x ∈ LinearMap.ker o.p := by
  rw [LinearMap.mem_ker,map_sub,o.inv,sub_self]

theorem stableMeet (M : Submodule K E) (hm : Stable o.T M) :
    Stable o.T (LinearMap.ker o.p ⊓ M) := by
  intro g x hx
  exact ⟨keeps o g x hx.1,hm g x hx.2⟩

theorem spread {B : Submodule K E} (stable : Stable o.T B)
    {x : E} (hx : x ∈ B) {g : G} (neq : o.T g x ≠ x) :
    LinearMap.ker o.p ≤ B := by
  have hz : LinearMap.ker o.p ⊓ B ≠ ⊥ := by
    intro h
    have hq : o.T g x - x ∈ LinearMap.ker o.p ⊓ B :=
      ⟨diff o g x,B.sub_mem (stable _ _ hx) hx⟩
    rw [h,Submodule.mem_bot] at hq
    exact neq (sub_eq_zero.mp hq)
  exact (o.simple _ inf_le_left (stableMeet o _ stable) hz).trans inf_le_right

theorem annihilates (x : E) (fixed : ∀ g, o.T g x = x)
    {m : E} (hm : m ∈ LinearMap.ker o.p) : o.form x m = 0 := by
  let H := LinearMap.ker (o.form x)
  have inv (g : G) (v : E) : o.form x (o.T g v) = o.form x v := by
    simpa only [fixed g] using o.iso g x v
  have sh : Stable o.T H := by
    intro g v hv
    change o.form x (o.T g v) = 0
    rw [inv]
    exact hv
  obtain ⟨v,_,g,hg⟩ := o.moves
  have hne : LinearMap.ker o.p ⊓ H ≠ ⊥ := by
    intro h
    have dh : o.T g v - v ∈ H := by
      change o.form x (o.T g v - v) = 0
      rw [map_sub,inv,sub_self]
    have di : o.T g v - v ∈ LinearMap.ker o.p ⊓ H := ⟨diff o g v,dh⟩
    rw [h,Submodule.mem_bot] at di
    exact hg (sub_eq_zero.mp di)
  have hi := o.simple _ inf_le_left (stableMeet o H sh) hne hm
  exact hi.2

end PairKernel
