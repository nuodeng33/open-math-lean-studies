import StagesB.Naturality
import StagesB.Truncate
import QuarterRankGeometry

/-! A normal block is the coefficient of degree one in the sign parameter.
Use two square-zero directions to prove additivity and scalar compatibility
for the actual ordered polynomial maps. -/
namespace MultiplicationBudget.BReflection.SourceDimension
open Polynomial StagesB
noncomputable section
set_option maxHeartbeats 1100000

abbrev Routing := Fin 31 → Fin 21 ⊕ Fin 10

def bit : Fin 21 ⊕ Fin 10 → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)

def route₁ : Routing := fun i =>
  if h : i.val < 13 then .inl ⟨i.val,by omega⟩
  else if h' : i.val < 21 then .inr ⟨i.val-13,by omega⟩
  else if h'' : i.val < 29 then .inl ⟨i.val-8,by omega⟩
  else .inr ⟨i.val-21,by omega⟩

def route₂ : Routing := fun i =>
  if h : i.val < 21 then .inl ⟨i.val,h⟩ else .inr ⟨i.val-21,by omega⟩

variable {E : Type} [CommRing E]

def assemble (s : Routing) (x : Fin 21 → E) (v : Fin 10 → E) : Fin 31 → E :=
  Sum.elim x v ∘ s

def tangent (p : E[X]) : D₂ E := quad (p.coeff 0) (p.coeff 1) 0 0

def oneJet : E[X] →+* D₂ E where
  toFun := tangent
  map_zero' := by simp [tangent]; rfl
  map_one' := by simp [tangent,coeff_one]; rfl
  map_add' p q := by apply quad_ext <;> simp [tangent]
  map_mul' p q := by apply quad_ext <;> simp [tangent,mul_one_row]

def combine (a b : E) : D₂ E →+* D₂ E where
  toFun p := quad (p₀ p) (a*p₁ p + b*p₂ p) 0 0
  map_zero' := by apply quad_ext <;> simp
  map_one' := by apply quad_ext <;> simp
  map_add' p q := by apply quad_ext <;> simp; ring
  map_mul' p q := by apply quad_ext <;> simp; ring

def twoInputs (s : Routing) (x : Fin 21 → E) (u v : Fin 10 → E) : Fin 31 → D₂ E :=
  Sum.elim (fun i => quad (x i) 0 0 0) (fun j => quad 0 (u j) (v j) 0) ∘ s

theorem lift_combine (s : Routing) (c : Level) (hc : ∀ i, c i % 2 = bit (s i))
    (x : Fin 21 → E) (u v : Fin 10 → E) (a b : E) :
    oneJet ∘ lift c (assemble s x (a • u + b • v)) = combine a b ∘ twoInputs s x u v := by
  funext i
  simp only [lift,Function.comp_apply,assemble,twoInputs,hc]
  cases s i <;> apply quad_ext <;>
    simp [oneJet,combine,bit,tangent,smul_eq_mul,coeff_C]

/-- Naturality with respect to the jet map and its specializations implies
linearity of the normal block. No assumptions on the fixed coordinates. -/
def normalBlock (s : Routing) (c : Level) (hc : ∀ i, c i % 2 = bit (s i))
    (A : (Fin 31 → E[X]) → Fin 15 → E[X])
    (B : (Fin 31 → D₂ E) → Fin 15 → D₂ E)
    (ha : ∀ y, oneJet ∘ A y = B (oneJet ∘ y))
    (hb : ∀ a b y, combine a b ∘ B y = B (combine a b ∘ y))
    (x : Fin 21 → E) : (Fin 10 → E) →ₗ[E] (Fin 15 → E) := by
  let Y (u : Fin 10 → E) (j : Fin 15) := (A (lift c (assemble s x u)) j).coeff 1
  have h (a b : E) (u v : Fin 10 → E) (j : Fin 15) :
      Y (a • u + b • v) j = a * p₁ (B (twoInputs s x u v) j) + b * p₂ (B (twoInputs s x u v) j) := by
    have e := ha (lift c (assemble s x (a • u + b • v)))
    rw [lift_combine s c hc,←hb] at e
    exact congrArg p₁ (congrFun e j)
  have lin (a b : E) (u v : Fin 10 → E) (j : Fin 15) :
      Y (a • u + b • v) j = a * Y u j + b * Y v j := by
    have e := h 1 0 u v j
    have f := h 0 1 u v j
    simp only [zero_smul,one_smul,zero_mul,one_mul,zero_add,add_zero] at e f
    rw [h,e,f]
  exact { toFun := Y
          map_add' := fun u v => funext fun j => by simpa using lin 1 1 u v j
          map_smul' := fun a u => funext fun j => by simpa using lin a 0 u u j }

#print axioms lift_combine
#print axioms normalBlock
end
end MultiplicationBudget.BReflection.SourceDimension
