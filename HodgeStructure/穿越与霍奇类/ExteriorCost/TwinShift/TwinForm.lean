import TwinSplit
import Mathlib.Tactic.FinCases

open Polynomial
namespace TwinShift
variable {R : Type*} [CommRing R]
variable {f h j : R[X]} {n m : ℕ}

noncomputable def front (n : ℕ) (f h : R[X]) : Matrix (Fin 2) (Fin 2) R[X] :=
  !![h*cut n f,h*spill n f;h*X^n,h]

noncomputable def back (n : ℕ) (f j : R[X]) : Matrix (Fin 2) (Fin 2) R[X] :=
  !![j,-(j*spill n f);-(j*X^n),j*cut n f]

theorem paired (hf : h*j*f=1-X^m) (n : ℕ) :
    front n f h * back n f j = (1-X^m : R[X]) • (1 : Matrix (Fin 2) (Fin 2) R[X]) ∧
    back n f j * front n f h = (1-X^m : R[X]) • (1 : Matrix (Fin 2) (Fin 2) R[X]) := by
  have e : h*j*(cut n f-spill n f*X^n) = 1-X^m := by rw [synth,hf]
  constructor <;> unfold front back <;> rw [Matrix.mul_fin_two] <;>
    apply Matrix.ext <;> intro i k <;> fin_cases i <;> fin_cases k <;>
    simp [smul_eq_mul,←e] <;> ring

noncomputable def signal (P : Matrix (Fin 2) (Fin 2) R[X]) : R :=
  (P 0 0).coeff 1 + (P 1 1).coeff 1

theorem flat (hn : 0<n) (hf : f.coeff 0=1) (hh : h.coeff 0=1) (hj : j.coeff 0=1) :
    ∀ i k, (front n f h i k).coeff 0 = (1:Matrix (Fin 2) (Fin 2) R) i k ∧
    (back n f j i k).coeff 0 = (1:Matrix (Fin 2) (Fin 2) R) i k := by
  obtain ⟨hc,_,hs,hx⟩ := sides n hn f
  intro i k
  fin_cases i <;> fin_cases k <;>
    simp [front,back,hc,hs,hx,hf,hh,hj]

theorem signals (hn : 0<n) (hf : f.coeff 0=1) (hh : h.coeff 0=1) (hj : j.coeff 0=1) :
    signal (front n f h) = f.coeff 1 + 2*h.coeff 1 ∧
    signal (back n f j) = f.coeff 1 + 2*j.coeff 1 := by
  obtain ⟨hc,hc₁,_,_⟩ := sides n hn f
  simp [signal, front, back, coeff₁, hc, hc₁, hf, hh, hj]
  constructor <;> ring

end TwinShift
