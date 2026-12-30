import FourWidth.Chain
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.RingEquiv
import Mathlib.Tactic.Ring

namespace FourWidth
open Finset

variable {I C H B R : Type*} [LinearOrder H] [CommRing R]
variable {D : B → Type*} [∀ i, CommRing (D i)]

def tip (v : B → I → H) (a b : I) (i : B) : Fin 3 :=
  if v i a < v i b then 0 else if v i b < v i a then 1 else 2

def At (π : ∀ i, R →+* D i) (i : B) (x : R) : Prop :=
  ∀ j, j ≠ i → π j x = 0

def Differences (π : ∀ i, R →+* D i) (z : I → R) (col : I → C) (v : B → I → H) : Prop :=
  ∀ i a b, col a = col b →
    (v i a < v i b → ∃ x, At π i x ∧ π i (z b) = π i (x * z a)) ∧
    (v i a = v i b → ∃ x, At π i x ∧ π i (z b - z a) = π i (x * z a))

theorem tip_lt (v : B → I → H) (a b : I) (i : B) :
    tip v a b i = 0 ↔ v i a < v i b := by
  rcases lt_trichotomy (v i a) (v i b) with h | h | h
  · simp [tip, h]
  · simp [tip, h]
  simp [tip, h, not_lt.mpr h.le]

theorem tip_gt (v : B → I → H) (a b : I) (i : B) :
    tip v a b i = 1 ↔ v i b < v i a := by
  rcases lt_trichotomy (v i a) (v i b) with h | h | h
  · simp [tip, h, not_lt.mpr h.le]
  · simp [tip, h]
  simp [tip, h, not_lt.mpr h.le]

theorem tip_eq (v : B → I → H) (a b : I) (i : B) :
    tip v a b i = 2 ↔ v i a = v i b := by
  rcases lt_trichotomy (v i a) (v i b) with h | h | h
  · simp [tip, h, h.ne]
  · simp [tip, h]
  simp [tip, h, not_lt.mpr h.le, h.ne']

variable {π : ∀ i, R →+* D i} {z : I → R} {col : I → C} {v : B → I → H}

theorem at_sub {i : B} {x y : R} (hx : At π i x) (hy : At π i y) : At π i (x-y) := by
  intro j hj
  rw [map_sub, hx j hj, hy j hj, sub_zero]

theorem local_difference (hp : Differences π z col v) (i : B) {a b c d : I}
    (hab : col a = col b) (hbc : col b = col c) (hcd : col c = col d)
    (h₁ : tip v a b = tip v b c) (h₂ : tip v b c = tip v c d) :
    ∃ x y, At π i x ∧ At π i y ∧ π i (z b - z c) = π i (x * z a + y * z d) := by
  have hz : At π i 0 := fun j _ => map_zero _
  rcases lt_trichotomy (v i a) (v i b) with h | h | h
  · have h' := (tip_lt v a b i).mpr h
    rw [h₁] at h'
    obtain ⟨x,hx,ex⟩ := (hp i a b hab).1 h
    obtain ⟨y,hy,ey⟩ := (hp i a c (hab.trans hbc)).1 (h.trans ((tip_lt v b c i).mp h'))
    exact ⟨x-y,0,at_sub hx hy,hz,by rw [map_sub,ex,ey,sub_mul,zero_mul,add_zero,map_sub]⟩
  · have h' := (tip_eq v a b i).mpr h
    rw [h₁] at h'
    obtain ⟨x,hx,ex⟩ := (hp i a b hab).2 h
    obtain ⟨y,hy,ey⟩ := (hp i a c (hab.trans hbc)).2 (h.trans ((tip_eq v b c i).mp h'))
    refine ⟨x-y,0,at_sub hx hy,hz,?_⟩
    rw [sub_mul, zero_mul, add_zero, map_sub (π i) (x * z a), ← ex, ← ey,
      ← map_sub, sub_sub_sub_cancel_right]
  have h' := (tip_gt v a b i).mpr h
  rw [h₁] at h'
  have hcb := (tip_gt v b c i).mp h'
  rw [h₂] at h'
  have hdc := (tip_gt v c d i).mp h'
  obtain ⟨x,hx,ex⟩ := (hp i d b (hbc.trans hcd).symm).1 (hdc.trans hcb)
  obtain ⟨y,hy,ey⟩ := (hp i d c hcd.symm).1 hdc
  exact ⟨0,x-y,hz,at_sub hx hy,by rw [map_sub,ex,ey,sub_mul,zero_mul,zero_add,map_sub]⟩


variable [Fintype B]

theorem only_one (x : B → R) (hx : ∀ i, At π i (x i)) (i : B) :
    π i (∑ j, x j) = π i (x i) := by
  rw [map_sum]
  exact Finset.sum_eq_single i (fun j _ h => hx j i (Ne.symm h)) (by simp)

theorem difference (hp : Differences π z col v)
    (hj : ∀ x y, (∀ i, π i x = π i y) → x = y) {a b c d : I}
    (hab : col a = col b) (hbc : col b = col c) (hcd : col c = col d)
    (h₁ : tip v a b = tip v b c) (h₂ : tip v b c = tip v c d) :
    ∃ x y, z b - z c = x * z a + y * z d := by
  choose x y hx hy hh using fun i => local_difference hp i hab hbc hcd h₁ h₂
  refine ⟨∑ i, x i, ∑ i, y i, hj _ _ ?_⟩
  intro i
  rw [hh i, map_add, map_mul, map_mul, map_add, map_mul, map_mul, only_one x hx, only_one y hy]

end FourWidth
