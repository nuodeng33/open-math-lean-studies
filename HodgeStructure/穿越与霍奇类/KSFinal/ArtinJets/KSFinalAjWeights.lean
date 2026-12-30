import Mathlib.Basic.Real.Basic
import KSFinalAjPareto

namespace KSFinal
noncomputable section
namespace ArtinJets
open Module Sections

open scoped Classical
variable {K V B : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup B] [Module K B]

def winner (F : ℕ→ℕ→Prop) (x y : ℕ) (a b : ℝ) :=
    ∀ u v,F u v → a*u+b*v≤a*x+b*y

def invisible (F : ℕ→ℕ→Prop) (x y : ℕ) :=
  ∀ a b : ℝ, 0≤a → 0≤b → 0<a+b → ¬winner F x y a b

variable {r i : ℕ} {F : ℕ→ℕ→Prop}

/-- Only three adjacent feasible values are required to refute every
    nonzero nonnegative scalarization at their middle point. -/
theorem strict_bend {x y m : ℕ} (h : 0<x)
    (before : F (x-1) (y+(m+1))) (after : F (x+1) (y-m)) (hm : m≤y) :
    invisible F x y := by
  intro a b _hb hn hp hw
  have hp1 := hw _ _ before
  have hp2 := hw _ _ after
  rw [Nat.cast_sub h] at hp1
  rw [Nat.cast_sub hm] at hp2
  push_cast at hp1 hp2
  have hz : b=0 := by linarith
  rw [hz] at hp2
  linarith

theorem Classified.hide (c : Classified r F) (hi : 0 < i) (hr : i<r) :
    invisible F i (total r i) := by
  obtain ⟨hl,hh⟩ := gap hi hr
  apply strict_bend (m:=r-i-1) hi
  · rw [show r-i-1+1=r-i by omega,← hl]
    exact c.witness _ (by omega)
  · rw [hh,Nat.add_sub_cancel]
    exact c.witness _ hr
  omega

theorem Classified.first (c : Classified r F) :
    winner F 0 (total r 0) 0 1 := by
  intro x y h
  obtain ⟨j,hj,_,hy⟩ := c.upper x y h
  have he := hy.trans (antitone (Nat.zero_le _) hj)
  simpa using (show (y:ℝ)≤(total r 0:ℝ) by exact_mod_cast he)

theorem Classified.last (c : Classified r F) :
    winner F r (total r r) 1 0 := by
  intro x y h
  obtain ⟨j,hj,hx,_⟩ := c.upper x y h
  simpa using (show (x:ℝ)≤(r:ℝ) by exact_mod_cast hx.trans hj)

end ArtinJets
end
end KSFinal
