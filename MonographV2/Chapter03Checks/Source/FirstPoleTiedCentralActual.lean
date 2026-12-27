import FirstPoleTiedCentralLower
import FirstPoleTiedCentralUpper

/-! The eleven equations in the two affine coefficients after the integral triangular changes. -/
namespace MultiplicationBudget.BReflection.Balanced.Compensated
noncomputable section
set_option maxRecDepth 96000
set_option maxHeartbeats 25000000

open Sparse

structure State (K : Type) where
  H : K
  S : K
  w : Fin 11 → K

variable {K F : Type} [CommRing K] [CommRing F]

def State.map (z : State K) (φ : K →+* F) : State F := ⟨φ z.H,φ z.S,φ ∘ z.w⟩
def State.ev (z : State K) := read (vec z.H z.S z.w)
def State.L (z : State K) :=
  z.w 0^2*z.S - 6*z.w 0*z.S + 6*z.w 2 + z.w 5
def State.N (z : State K) := z.w 0*z.L+z.H

theorem State.ev_map (z : State K) (φ : K →+* F) (q : IP) :
    φ (z.ev q)=(z.map φ).ev q := by
  rw [ev,read_map,vec_map];rfl

theorem State.L_map (z : State K) (φ : K →+* F) : φ z.L=(z.map φ).L := by
  simp only [L,map,map_add,map_sub,map_mul,map_pow,map_ofNat,Function.comp_apply]

theorem State.N_map (z : State K) (φ : K →+* F) : φ z.N=(z.map φ).N := by
  rw [N,map_add,map_mul,L_map]; rfl

def State.row (z : State K) (c : K) (j : Fin 11) :=
  z.ev (intercept j)+c*z.ev (slope j)=0

theorem State.equations (z : State K) (h1 : z.w 1=1) (h8 : z.w 8=1) (c : K)
    (eq : ∀ j,fragment z.H z.S z.w 0 j+c*fragment z.H z.S z.w 1 j=0) : ∀ j,z.row c j := by
  have plain (j : Fin 11) : z.ev (rawPart 0 j)+c*z.ev (rawPart 1 j)=0 := by
    unfold ev
    rw [agrees z.H z.S z.w h1 h8,agrees z.H z.S z.w h1 h8,eq j]
  have flat (j : Fin 11) (hi : rawPart 0 j=intercept j) (hj : rawPart 1 j=slope j) :
      z.row c j := by
    unfold row
    rw [←hi,←hj]
    exact plain j
  have h4 : z.ev I4+c*z.ev J4=0 := flat 4 rawI4 rawJ4
  have h5 : z.ev I5+c*z.ev J5=0 := flat 5 rawI5 rawJ5
  have h6 : z.ev I6+c*z.ev J6=0 := by
    have h := plain 6
    unfold ev at h h4 ⊢
    rw [changeI6,changeJ6]
    linear_combination h+2*z.w 0*z.S*h4
  have h7 : z.ev I7+c*z.ev J7=0 := by
    have h := plain 7
    unfold ev at h h4 h5 h6 ⊢
    rw [changeI7,changeJ7]
    linear_combination h+2*z.w 0*h6+2*h5+(2*z.w 2-3*z.w 0*z.S)*h4
  intro j
  fin_cases j
  · exact flat 0 rawI0 rawJ0
  · exact flat 1 rawI1 rawJ1
  · exact flat 2 rawI2 rawJ2
  · exact flat 3 rawI3 rawJ3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact flat 8 rawI8 rawJ8
  · exact flat 9 rawI9 rawJ9
  · exact flat 10 rawI10 rawJ10

theorem State.Izero (z : State K) (c : K) (h : ∀ j,z.row c j) :
    z.ev I0=0 ∧ ∀ i,z.ev (intercept (quotRow i))=0 := by
  have aux (j : Fin 11) (e : slope j=[]) : z.ev (intercept j)=0 := by
    have q := h j
    have nz : z.ev (slope j)=0 := by rw [e]; rfl
    rw [row,nz,mul_zero,add_zero] at q
    exact q
  refine ⟨aux 0 rfl,?_⟩
  intro i
  fin_cases i <;> exact aux _ rfl

#print axioms State.ev_map
#print axioms State.L_map
#print axioms State.N_map
#print axioms State.equations
#print axioms State.Izero
end
end MultiplicationBudget.BReflection.Balanced.Compensated
