import TwinTrigger

namespace TwinShift
open Polynomial
variable {R : Type*} [CommRing R] {k l m : ℕ} {P Q : Matrix (Fin 2) (Fin 2) R[X]}

theorem Pair.swap (p : Pair m k l P Q) : Pair m l k Q P := by
  obtain ⟨h,a,b,c,d,e⟩ := p
  refine ⟨h.symm,fun i j => (a i j).symm,c,b,?_,?_⟩
  · rw [e]
    exact neg_ne_zero.mpr d
  · rw [e,neg_neg]

theorem all_profiles [IsDomain R] {z : R}
    (hz : z^m=1) (hp : ∀ i, 0<i → i<m → z^i≠1)
    (hm : 4≤m) (hk : 2≤k) (hl : 2≤l) (ha : k+l=m+1) :
    ∃ P Q : Matrix (Fin 2) (Fin 2) R[X], Pair m k l P Q := by
  rcases le_total k l with c|c
  · exact existence hz hp hm hk c ha
  obtain ⟨Q,P,p⟩ := existence hz hp hm hl c (by omega)
  exact ⟨P,Q,p.swap⟩

noncomputable def feedback (m L : ℕ) (P : Matrix (Fin 2) (Fin 2) R[X]) : Sq R L :=
  Matrix.of fun i j =>
    if j.2.val+1=L ∧ i.2.val=L + wt m j.1 - (wt m i.1 + (2*m+1)) then
      -(P i.1 j.1).coeff 1
    else 0

theorem pulse_nonzero [IsDomain R] [CharZero R] (p : Pair m k l P Q)
    (hm : 4≤m) (hk : 2≤k) :
    let W := shift R ((2*m)*k) 1
    Matrix.trace (vary W (feedback m ((2*m)*k) P) (2*m) * W) ≠ 0 := by
  intro W
  have h : 2*m<2*m*k := by nlinarith
  apply step_nonzero p _ h (by omega)
  · intro i j ne
    rw [feedback,Matrix.of_apply,ite_eq_right]
    intro eq
    omega
  · intro i
    rw [feedback,Matrix.of_apply,ite_eq_left]
    simp only
    omega

theorem trigger [IsDomain R] [CharZero R] {z : R}
    {A : Type*} [CommRing A] {y r : A} {φ : R[X] →+* A}
    (hz : z^m=1) (hp : ∀ i, 0<i → i<m → z^i≠1)
    (hm : 4≤m) (hk : 2≤k) (hl : 2≤l) (ha : k+l=m+1)
    (hu : y*r=1) (ht : (φ X)^m=0) :
    ∃ P Q : Matrix (Fin 2) (Fin 2) R[X],
      Pair m k l P Q ∧
      stretch k m φ y r P * stretch l m φ y r Q =
       y^((2*m)*(m+1)) • (1:Matrix (Fin 2) (Fin 2) A) ∧
      let W := shift R ((2*m)*k) 1
      Matrix.trace (vary W (feedback m ((2*m)*k) P) (2*m) * W) ≠ 0 := by
  obtain ⟨P,Q,p⟩ := all_profiles hz hp hm hk hl ha
  refine ⟨P,Q,p,?_,pulse_nonzero p hm hk⟩
  rw [composed hu ht p,ha]

end TwinShift
