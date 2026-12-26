module
public import PencilJac.Atoms
public import PencilJac.Criterion
public import PencilJac.Triangular

/-! Evaluate the actual derivative before reducing integers modulo 101.
The rational Jacobian is the same integer matrix viewed in characteristic zero. -/
@[expose] public section
namespace MultiplicationBudget.PencilJac
open MvPolynomial Matrix
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 50000

def sampleInt (i : Ix) : ℤ := i.val + 1
def sample (i : Ix) : ℚ := sampleInt i

def slope (j : Ix) : List Ix → ℤ
  | [] => 0
  | i::p => (if i = j then word sampleInt p else 0) + sampleInt i * slope j p

def tangent (j : Ix) : Terms → ℤ
  | [] => 0
  | a::p => a.weight * slope j a.indices + tangent j p

abbrev inputVars : Ix → MvPolynomial Ix ℚ := X

theorem word_at_sample : ∀ p, aeval sample (word inputVars p) = ((word sampleInt p : ℤ) : ℚ)
  | [] => by simp [word]
  | i::p => by
    rw [word,word,map_mul,word_at_sample p,Int.cast_mul,inputVars,aeval_X]
    rfl

theorem word_tangent (j : Ix) : ∀ p,
    aeval sample (pderiv j (word inputVars p)) = (slope j p : ℚ)
  | [] => by simp [word,slope]
  | i::p => by
    rw [word,pderiv_mul,map_add,map_mul,map_mul,word_at_sample,word_tangent j p,
      slope,Int.cast_add,Int.cast_mul]
    by_cases h : i = j <;> simp [inputVars,sample,h]

theorem tangent_correct (j : Ix) : ∀ p,
    aeval sample (pderiv j (value inputVars p)) = (tangent j p : ℚ)
  | [] => by simp [value,tangent]
  | a::p => by
    rw [value,map_add,map_add,tangent_correct j p,pderiv_mul,Derivation.map_intCast,
      zero_mul,zero_add,map_mul,word_tangent,tangent,Int.cast_add,Int.cast_mul,map_intCast]

def sampleMatrix (rows : Ix → Terms) : Matrix Ix Ix ℤ := fun i j => tangent j (rows i)
def symbolic (rows : Ix → Terms) : Forms 31 := fun i => value inputVars (rows i)

theorem sample_matrix (rows : Ix → Terms) :
    (aeval sample : MvPolynomial Ix ℚ →ₐ[ℚ] ℚ).toRingHom.mapMatrix
      (jacobian (symbolic rows)) =
      (Int.castRingHom ℚ).mapMatrix (sampleMatrix rows) := by
  ext i j
  exact tangent_correct j (rows i)

def correct (rows : Ix → Terms) (a : ℕ) : Prop :=
  ∀ i j : Ix, tangent j (rows i) % 101 = (cell a i j : ℤ)

theorem sample_reduction {rows : Ix → Terms} {a : ℕ} (hc : correct rows a) :
    (Int.castRingHom K101).mapMatrix (sampleMatrix rows) = entries a := by
  ext i j
  change (tangent j (rows i) : K101) = (cell a i j : K101)
  rw [← ZMod.intCast_mod (tangent j (rows i)) 101]
  change ((tangent j (rows i) % 101 : ℤ) : K101) = (cell a i j : K101)
  rw [hc,Int.cast_natCast]

theorem symbolic_independent (rows : Ix → Terms) (a : ℕ)
    (hc : correct rows a) (hd : (entries a).det ≠ 0) : AlgebraicIndependent ℚ (symbolic rows) := by
  apply independent_of_det
  intro h
  have t := congrArg Matrix.det (sample_matrix rows)
  rw [←RingHom.map_det,←RingHom.map_det,h,map_zero] at t
  have hn : (sampleMatrix rows).det = 0 := by
    apply Int.cast_injective (α:=ℚ)
    simpa using t.symm
  apply hd
  rw [←sample_reduction hc,← RingHom.map_det,hn,map_zero]

def colG (i : Ix) : Ix := ⟨i.val%16*2 + i.val/16, by omega⟩
def colH (i : Ix) : Ix := ⟨i.val%8*4 + i.val/8, by omega⟩

theorem natural_order (f : Forms 31) (perm inv : Ix → Ix)
    (h : ∀ i, perm (inv i) = i) (hf : AlgebraicIndependent ℚ (f ∘ perm)) :
    AlgebraicIndependent ℚ f := by
  have he : (f ∘ perm) ∘ inv = f := funext fun i => congrArg f (h i)
  rw [← he]
  exact hf.comp inv (Function.LeftInverse.injective h)

#print axioms tangent_correct
#print axioms sample_reduction
#print axioms symbolic_independent
end
end MultiplicationBudget.PencilJac
