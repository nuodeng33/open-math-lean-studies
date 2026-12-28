module
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.CharP.Basic

/-! Simultaneous change of coordinates in each of the two directions.
A fixed coordinate stays in the ground ring. -/
@[expose] public section
namespace MultiplicationBudget.PencilTwist
noncomputable section
set_option maxHeartbeats 1200000
variable {R S : Type} [CommRing R] [CommRing S]
abbrev Q2 (R : Type) [CommRing R] := QuadraticAlgebra R 2 0
abbrev V (R : Type) := Fin 31 → R
abbrev Swap := Fin 31 → Fin 31

def mapPair (φ : R →+* S) : Q2 R →+* Q2 S where
  toFun z := ⟨φ z.re,φ z.im⟩
  map_zero' := by ext <;> simp
  map_one' := QuadraticAlgebra.ext (map_one φ) (map_zero φ)
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp [map_ofNat]

def realize (θ : R) (ht : θ^2 = 2) : Q2 R →+* R where
  toFun z := z.re + θ*z.im
  map_zero' := by simp
  map_one' := by change (1:R)+θ*0=1; simp
  map_add' z w := by simp; ring
  map_mul' z w := by
    simp
    linear_combination -z.im*w.im*ht

def pair (s : Swap) (x : V R) (i : Fin 31) : Q2 R :=
  if i < s i then ⟨x i,x (s i)⟩
  else if s i < i then ⟨x (s i),-x i⟩
  else ⟨x i,0⟩

def recover (s : Swap) (x : V (Q2 R)) : V R :=
  fun i => if s i < i then -(x i).im else (x i).re

def split (s : Swap) (θ : R) (x : V R) (i : Fin 31) :=
  if i < s i then x i + θ*x (s i)
  else if s i < i then x (s i) - θ*x i
  else x i

theorem pair_natural (s : Swap) (x : V R) (φ : R →+* S) :
    mapPair φ ∘ pair s x = pair s (φ ∘ x) := by
  funext i
  simp only [Function.comp_apply,pair]
  split_ifs <;> simp [mapPair]

theorem recover_natural (s : Swap) (x : V (Q2 R)) (φ : R →+* S) :
    φ ∘ recover s x = recover s (mapPair φ ∘ x) := by
  funext i
  simp only [Function.comp_apply,recover]
  split <;> simp [mapPair]

theorem realize_pair (s : Swap) (θ : R) (ht : θ^2 = 2) (x : V R) :
    realize θ ht ∘ pair s x = split s θ x := by
  funext i
  simp only [Function.comp_apply,pair,split]
  split_ifs <;> simp [realize,sub_eq_add_neg]

theorem pair_exchange (s : Swap) (hs : Function.Involutive s) (x : V R) :
    starRingEnd (Q2 R) ∘ pair s x = pair s x ∘ s := by
  funext i
  rcases lt_trichotomy i (s i) with hi|hi|hi
  · simp [pair,hs i,hi,hi.not_gt,starRingEnd_apply,QuadraticAlgebra.star_mk]
  · have h : s i = i := hi.symm
    simp only [Function.comp_apply,pair,h,lt_self_iff_false,↓reduceIte,starRingEnd_apply,
      QuadraticAlgebra.star_mk,mul_zero,add_zero,neg_zero]
  · simp [pair,hs i,hi,hi.not_gt,starRingEnd_apply,QuadraticAlgebra.star_mk]

theorem pair_recover {E : Type} [Field E] [CharZero E]
    (s : Swap) (hs : Function.Involutive s) (x : V (Q2 E))
    (h : starRingEnd (Q2 E) ∘ x = x ∘ s) :
    pair s (recover s x) = x := by
  funext i
  have he : star (x i) = x (s i) := congrFun h i
  rcases lt_trichotomy i (s i) with hi|hi|hi
  · simp [pair,recover,hs i,hi,hi.not_gt,←he]
  · have hi' := hi.symm
    rw [hi'] at he
    have hm : -(x i).im = (x i).im := congrArg QuadraticAlgebra.im he
    have hz := CharZero.neg_eq_self_iff.mp hm
    apply QuadraticAlgebra.ext <;> simp [pair,recover,hi',hz]
  · simp [pair,recover,hs i,hi,hi.not_gt,←he]

variable {E : Type} [Field E] [CharZero E]

def unsplit (s : Swap) (θ : E) (y : V E) (i : Fin 31) : E :=
  if i < s i then (y i + y (s i))/2
  else if s i < i then (y (s i) - y i)/(2*θ)
  else y i

def splitEquiv (s : Swap) (hs : Function.Involutive s) (θ : E) (ht : θ ≠ 0) : V E ≃ V E where
  toFun := split s θ
  invFun := unsplit s θ
  left_inv x := by
    funext i
    rcases lt_trichotomy i (s i) with hi|hi|hi
    · simp [split,unsplit,hs i,hi,hi.not_gt]
    · simp [split,unsplit,hi.symm]
    · simp [split,unsplit,hs i,hi,hi.not_gt]
      field_simp
      ring
  right_inv y := by
    funext i
    rcases lt_trichotomy i (s i) with hi|hi|hi
    · simp [split,unsplit,hs i,hi,hi.not_gt]
      field_simp
      ring
    · simp [split,unsplit,hi.symm]
    · simp [split,unsplit,hs i,hi,hi.not_gt]
      field_simp
      ring

#print axioms realize_pair
#print axioms pair_recover
#print axioms splitEquiv
end
end MultiplicationBudget.PencilTwist
