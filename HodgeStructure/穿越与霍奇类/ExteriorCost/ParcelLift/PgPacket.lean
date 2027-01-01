import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Data.Fintype.Pigeonhole

namespace Crown
open Equiv Equiv.Perm

variable {A B : Type}

def Lifts (s : Perm A) (g : Perm (A × B)) : Prop :=
  ∀ x, (g x).1 = s x.1

variable {s t : Perm A} {g h : Perm (A × B)}

theorem Lifts.mul (hs : Lifts s g) (ht : Lifts t h) : Lifts (s*t) (g*h) := by
  intro x
  exact (hs (h x)).trans (congrArg s (ht x))

theorem Lifts.inv (hs : Lifts s g) : Lifts s⁻¹ g⁻¹ := by
  intro x
  apply s.injective
  rw [← hs]
  simp

def Rest (g : Perm (A × B)) (U : Finset A) : Prop := ∀ x : A × B, x.1 ∈ U → g x = x

variable {U : Finset A}

theorem Rest.mul (hg : Rest g U) (hh : Rest h U) : Rest (g*h) U := by
  intro x hx
  rw [Perm.mul_apply, hh x hx, hg x hx]

theorem Rest.inv (hg : Rest g U) : Rest g⁻¹ U := by
  intro x hx
  apply g.injective
  simp [hg x hx]

def ferry (h : Lifts s g) (i : A) : Perm B where
  toFun b := (g (i,b)).2
  invFun b := (g⁻¹ (s i,b)).2
  left_inv b := by
    change (g⁻¹ (s i, (g (i,b)).2)).2 = _
    rw [show s i = (g (i,b)).1 from (h (i,b)).symm]
    simp
  right_inv b := by
    change (g (i, (g⁻¹ (s i,b)).2)).2 = _
    have hi : (g⁻¹ (s i,b)).1 = i := by
      rw [h.inv]
      simp
    have eq : (i, (g⁻¹ (s i,b)).2) = g⁻¹ (s i,b) := Prod.ext hi.symm rfl
    rw [eq]
    simp

theorem lift_at (hs : Lifts s g) (i : A) (b : B) :
    g (i,b) = (s i, ferry hs i b) := Prod.ext (hs _) rfl

def Full [DecidableEq A] [Fintype A] (G : Subgroup (Perm (A × B))) : Prop :=
  ∀ s ∈ alternatingGroup A, ∃ g ∈ G, Lifts s g

end Crown
