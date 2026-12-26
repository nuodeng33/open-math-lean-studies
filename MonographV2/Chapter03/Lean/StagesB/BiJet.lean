module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Tactic.Ring

/-! Two distinct nilpotent directions, with the mixed coefficient retained.
The order of components is 00,10,01,11. -/
@[expose] public section
namespace MultiplicationBudget.StagesB
open Polynomial
noncomputable section
set_option maxHeartbeats 1000000

abbrev D₂ (R : Type) := DualNumber (DualNumber R)

variable {R S : Type}

def quad (a b c d : R) : D₂ R := ⟨⟨a,c⟩,⟨b,d⟩⟩

def p₀ (q : D₂ R) := q.fst.fst
def p₁ (q : D₂ R) := q.snd.fst
def p₂ (q : D₂ R) := q.fst.snd
def p₃ (q : D₂ R) := q.snd.snd

lemma quad_ext {x y : D₂ R} (h₀ : p₀ x = p₀ y) (h₁ : p₁ x = p₁ y)
    (h₂ : p₂ x = p₂ y) (h₃ : p₃ x = p₃ y) : x = y :=
  TrivSqZeroExt.ext (TrivSqZeroExt.ext h₀ h₂) (TrivSqZeroExt.ext h₁ h₃)

lemma unpack (x : D₂ R) : quad (p₀ x) (p₁ x) (p₂ x) (p₃ x) = x := rfl

@[simp] lemma p₀_quad (a b c d : R) : p₀ (quad a b c d) = a := rfl
@[simp] lemma p₁_quad (a b c d : R) : p₁ (quad a b c d) = b := rfl
@[simp] lemma p₂_quad (a b c d : R) : p₂ (quad a b c d) = c := rfl
@[simp] lemma p₃_quad (a b c d : R) : p₃ (quad a b c d) = d := rfl

variable [CommRing R] [CommRing S]

@[simp] lemma p₀_add (x y : D₂ R) : p₀ (x+y) = p₀ x + p₀ y := rfl
@[simp] lemma p₀_zero : p₀ (0 : D₂ R) = 0 := rfl
@[simp] lemma p₀_one : p₀ (1 : D₂ R) = 1 := rfl
@[simp] lemma p₁_add (x y : D₂ R) : p₁ (x+y) = p₁ x + p₁ y := rfl
@[simp] lemma p₁_zero : p₁ (0 : D₂ R) = 0 := rfl
@[simp] lemma p₁_one : p₁ (1 : D₂ R) = 0 := rfl
@[simp] lemma p₂_add (x y : D₂ R) : p₂ (x+y) = p₂ x + p₂ y := rfl
@[simp] lemma p₂_zero : p₂ (0 : D₂ R) = 0 := rfl
@[simp] lemma p₂_one : p₂ (1 : D₂ R) = 0 := rfl
@[simp] lemma p₃_add (x y : D₂ R) : p₃ (x+y) = p₃ x + p₃ y := rfl
@[simp] lemma p₃_zero : p₃ (0 : D₂ R) = 0 := rfl
@[simp] lemma p₃_one : p₃ (1 : D₂ R) = 0 := rfl

@[simp] lemma p₀_mul (x y : D₂ R) : p₀ (x*y) = p₀ x * p₀ y := rfl
@[simp] lemma p₁_mul (x y : D₂ R) : p₁ (x*y) = p₀ x * p₁ y + p₁ x * p₀ y := rfl
@[simp] lemma p₂_mul (x y : D₂ R) : p₂ (x*y) = p₀ x * p₂ y + p₂ x * p₀ y := rfl
@[simp] lemma p₃_mul (x y : D₂ R) :
    p₃ (x*y) = p₀ x*p₃ y + p₂ x*p₁ y + (p₁ x*p₂ y + p₃ x*p₀ y) := rfl

lemma constant_mul (a : R) (x : D₂ R) :
    quad a 0 0 0 * x = quad (a*p₀ x) (a*p₁ x) (a*p₂ x) (a*p₃ x) := by
  apply quad_ext <;> simp

def embed : R →+* D₂ R where
  toFun a := quad a 0 0 0
  map_zero' := rfl
  map_one' := rfl
  map_mul' a b := by apply quad_ext <;> simp
  map_add' a b := by apply quad_ext <;> simp

def transform (f : R →+* S) (b c : S) : D₂ R →+* D₂ S where
  toFun x := quad (f (p₀ x)) (b*f (p₁ x)) (c*f (p₂ x)) (b*c*f (p₃ x))
  map_zero' := by apply quad_ext <;> simp
  map_one' := by apply quad_ext <;> simp
  map_add' x y := by apply quad_ext <;> simp [mul_add]
  map_mul' x y := by apply quad_ext <;> simp <;> ring

def swap (R : Type) [CommRing R] : D₂ R →+* D₂ R where
  toFun x := quad (p₀ x) (p₂ x) (p₁ x) (p₃ x)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' x y := by
    apply quad_ext <;> simp
    ring

end
end MultiplicationBudget.StagesB
