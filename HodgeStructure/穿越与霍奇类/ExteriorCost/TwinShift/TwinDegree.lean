import TwinForm

open Polynomial
namespace TwinShift
variable {R : Type*} [CommRing R]
variable {f h j : R[X]} {n m k l : ℕ}

def Bounds (P : Matrix (Fin 2) (Fin 2) R[X]) (k : ℕ) : Prop :=
  (P 0 0).natDegree < k ∧ (P 0 1).natDegree ≤ k ∧
  (P 1 0).natDegree < k ∧ (P 1 1).natDegree < k

theorem degree_front [Nontrivial R] (hf : f.natDegree ≤ 2*n+1) (hh : h.natDegree+n < k) :
    Bounds (front n f h) k := by
  obtain ⟨a,b⟩ := deg n f hf
  have x : (h*cut n f).natDegree ≤ h.natDegree + (cut n f).natDegree := natDegree_mul_le
  have y : (h*spill n f).natDegree ≤ h.natDegree + (spill n f).natDegree := natDegree_mul_le
  have z : (h*X^n).natDegree ≤ h.natDegree + (X^n:R[X]).natDegree := natDegree_mul_le
  rw [natDegree_X_pow] at z
  change (h*cut n f).natDegree < k ∧ (h*spill n f).natDegree ≤ k ∧
      (h*X^n).natDegree < k ∧ h.natDegree < k
  omega

theorem degree_back [Nontrivial R] (hf : f.natDegree ≤ 2*n+1) (hj : j.natDegree+n < l) :
    Bounds (back n f j) l := by
  have hp := degree_front hf hj
  change (j*cut n f).natDegree < l ∧ (j*spill n f).natDegree ≤ l ∧
      (j*X^n).natDegree < l ∧ j.natDegree < l at hp
  change j.natDegree < l ∧ (-(j*spill n f)).natDegree ≤ l ∧
      (-(j*X^n)).natDegree < l ∧ (j*cut n f).natDegree < l
  rw [natDegree_neg,natDegree_neg]
  exact ⟨hp.2.2.2,hp.2.1,hp.2.2.1,hp.1⟩

theorem elementary (hf : h*j*f=1-X^m) (hm : 1<m)
    (hf₀ : f.coeff 0=1) (hh₀ : h.coeff 0=1) (hj₀ : j.coeff 0=1) :
    f.coeff 1 + h.coeff 1 + j.coeff 1=0 := by
  have x := congrArg (fun p => p.coeff 1) hf
  rw [coeff₁,coeff₀,coeff₁,coeff_sub,coeff_one,coeff_X_pow,ite_eq_right (Nat.ne_of_lt hm)] at x
  simp [hf₀,hh₀,hj₀] at x
  convert x using 1
  ring

end TwinShift
