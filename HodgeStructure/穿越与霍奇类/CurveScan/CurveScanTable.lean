import CurveScanLevel
import Mathlib.Algebra.Group.Submonoid.Membership

namespace CurveScan
variable {I G : Type*} [Group G] [DistribMulAction G (I → ℤ)]

def label (g : G) : Set.range (state (G:=G) (I:=I)) := ⟨state g,g,rfl⟩

theorem left_label (a g h : G) (he : label (I:=I) g = label h) :
    label (I:=I) (a*g) = label (a*h) := by
  apply Subtype.ext
  have e : state (I:=I) g = state h := congrArg Subtype.val he
  change state (a*g) = state (a*h)
  funext i
  rw [state_mul, state_mul, e]

variable (S : Finset G) (rep : Set.range (state (G:=G) (I:=I)) → G)
    (hr : ∀ t, label (rep t) = t) (gen : Submonoid.closure (S : Set G) = ⊤)

def table (x : I → ℤ) : Prop :=
  rep (label 1) • x = x ∧
  ∀ t, ∀ a ∈ S, rep (label (a * rep t)) • x = a • (rep t • x)

include hr gen in
theorem propagate (x : I → ℤ) (ok : table S rep x) (g : G) :
    rep (label g) • x = g • x := by
  refine Submonoid.induction_of_closure_eq_top_left
    (motive := fun t => rep (label t) • x = t • x) gen g ?_ ?_
  · rw [one_smul]
    exact ok.1
  · intro a ha b ih
    have e := left_label a _ b (hr (label b))
    rw [← e, ok.2 _ a ha, ih, mul_smul]

include hr gen in
theorem finite_table [Finite I] (x : I → ℤ) :
    (MulAction.orbit G x).Finite ↔ table S rep x := by
  constructor
  · intro h
    have key (g : G) : rep (label g) • x = g • x := by
      exact (level_test x).mp h _ g (congrArg Subtype.val (hr (label g)))
    refine ⟨(key 1).trans (one_smul G x),?_⟩
    intro t a _
    rw [key, mul_smul]
  · intro h
    apply (level_test x).mpr
    intro g k e
    have eq : label (I:=I) g = label k := Subtype.ext e
    exact ((propagate S rep hr gen x h g).symm.trans (by rw [eq])).trans
      (propagate S rep hr gen x h k)

end CurveScan
