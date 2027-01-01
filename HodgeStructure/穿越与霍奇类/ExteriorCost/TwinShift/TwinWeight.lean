import TwinGlobal
namespace TwinShift
open Polynomial
variable {R : Type*} [CommRing R] {P Q : Matrix (Fin 2) (Fin 2) R[X]}
variable {m b k l : ℕ}

def wt (m : ℕ) (i : Fin 2) := if i=0 then 0 else m

theorem wt_le (m : ℕ) (i : Fin 2) : wt m i ≤ m := by
  unfold wt
  split <;> omega

theorem exp_bound (hb : b≤m) (bd : Bounds P b)
    (i j : Fin 2) {s : ℕ} (h : (P i j).coeff s≠0) :
    wt m i + (2*m+1)*s ≤ (2*m)*b + wt m j := by
  have h₀ := le_natDegree_of_ne_zero h
  by_cases ht : s<b
  · have h₁ := Nat.mul_le_mul_left (2*m) (Nat.succ_le_of_lt ht)
    have h₂ := wt_le m i
    rw [Nat.add_mul,one_mul]
    rw [Nat.mul_succ] at h₁
    omega
  obtain ⟨a,c,d,e⟩ := bd
  have h₁ : i=0 ∧ j=1 ∧ s=b := by
    fin_cases i <;> fin_cases j <;> simp_all <;> omega
  obtain ⟨rfl,rfl,rfl⟩ := h₁
  simp [wt,Nat.add_mul]
  omega

theorem exp_drop (i j : Fin 2) {s : ℕ} (h : 0<s) :
    (2*m)*b + wt m j - (wt m i + (2*m+1)*s) < (2*m)*b ∨ (2*m)*b=0 := by
  have h₁ := Nat.mul_le_mul_left (2*m+1) h
  have h₂ := wt_le m j
  rw [Nat.mul_one] at h₁
  omega

variable {A : Type*} [CommRing A] {z r τ : A} {φ : R[X] →+* A}

noncomputable def stretch (b m : ℕ) (φ : R[X] →+* A) (z r : A)
    (P : Matrix (Fin 2) (Fin 2) R[X]) : Matrix (Fin 2) (Fin 2) A :=
  Matrix.of fun i j => r^(wt m i)*z^((2*m)*b+wt m j)*φ (P i j)

theorem term (hb : b≤m) (bd : Bounds P b)
    (i j : Fin 2) {s : ℕ} (h : (P i j).coeff s≠0)
    (hu : z*r=1) (ht : z^(2*m+1)*φ X=τ) :
    r^(wt m i)*z^((2*m)*b+wt m j)*φ (C ((P i j).coeff s)*X^s) =
    z^((2*m)*b+wt m j-(wt m i+(2*m+1)*s)) * φ (C ((P i j).coeff s)) * τ^s := by
  have e : r^(wt m i)*z^(wt m i)=1 := by rw [←mul_pow,mul_comm,hu,one_pow]
  rw [←ht, map_mul,map_pow]
  have v := exp_bound hb bd i j h
  let n := (2*m)*b+wt m j-(wt m i+(2*m+1)*s)
  have d : z^((2*m)*b+wt m j) = z^n*z^(wt m i)*z^((2*m+1)*s) := by
    rw [←pow_add,←pow_add,Nat.add_assoc,Nat.sub_add_cancel v]
  rw [d,mul_pow,←pow_mul]
  conv_rhs => rw [←one_mul (z^_),←e]
  ring

end TwinShift
