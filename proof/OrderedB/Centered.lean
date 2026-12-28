module

public import MatrixCertificates.MultiplicationChartDimension
public import MatrixCertificates.MultiplicationScaling

/-! The centered monic ordered B gates. The two coordinates of the first factor of gate five are left explicit. -/
@[expose] public section
namespace MultiplicationBudget.OrderedB
open Filter Topology Polynomial
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000

variable {R : Type*} [CommRing R] {p q : R[X]} {m n : ℕ}

structure Centered (p : R[X]) (n : ℕ) : Prop where
  monic : p.Monic
  degree : p.natDegree = n
  zero : p.nextCoeff = 0

lemma Centered.top (h : Centered p n) : p.coeff n = 1 := h.degree ▸ h.monic.coeff_natDegree

lemma Centered.prev (h : Centered p n) (hn : 0 < n) : p.coeff (n-1) = 0 := by
  simpa only [nextCoeff_of_natDegree_pos (h.degree.symm ▸ hn : 0 < p.natDegree), h.degree]
    using h.zero

lemma Centered.mul (hp : Centered p m) (hq : Centered q n) : Centered (p*q) (m+n) := by
  refine ⟨hp.monic.mul hq.monic,?_,?_⟩
  · rw [hp.monic.natDegree_mul hq.monic,hp.degree,hq.degree]
  · rw [hp.monic.nextCoeff_mul hq.monic,hp.zero,hq.zero,zero_add]

lemma Centered.add (hp : Centered p n) (hq : q.natDegree + 1 < n) :
    Centered (p+q) n := by
  have hh : q.degree < p.degree := degree_lt_degree (by rw [hp.degree]; omega)
  have hd : (p+q).natDegree = n := (natDegree_add_eq_left_of_degree_lt hh).trans hp.degree
  refine ⟨hp.monic.add_of_left hh,hd,?_⟩
  rw [nextCoeff_of_natDegree_pos (by omega : 0 < (p+q).natDegree),hd,coeff_add,
    hp.prev (by omega),coeff_eq_zero_of_natDegree_lt (by omega),zero_add]

variable [Nontrivial R]

lemma centered_X_four : Centered (X^4 : R[X]) 4 := by
  refine ⟨monic_X_pow _,natDegree_X_pow _,?_⟩
  rw [nextCoeff_of_natDegree_pos (by simp : 0 < (X^4 : R[X]).natDegree),natDegree_X_pow]
  norm_num [coeff_X_pow]

end
end MultiplicationBudget.OrderedB
