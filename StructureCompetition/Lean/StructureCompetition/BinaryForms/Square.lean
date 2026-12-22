module

public import StructureCompetition.BinaryForms.Quotient

/-! Exclusion of every real projective square factor, including the square of the vertical equation. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

variable {d : ℕ} {P D : ℝ[X]} {a b : ℝ}

theorem rotor_lin (a b : ℝ) : rotor 1 (lin a b)=lin b (-a) := by
  simp only [rotor,lin,edge,derivative_add,derivative_mul,derivative_C,derivative_X,
    map_neg,Nat.cast_one,one_smul]
  ring

theorem LocalMaximum.exclude_square (hm : LocalMaximum (d+2) P)
    (hn : Nonconstant (d+2) P) (h : a≠0 ∨ b≠0) (hD : Form d D) :
    rotor (d+2) P ≠ lin a b^2*D := by
  intro e
  have hd : D≠0 := by
    intro hz
    rw [hz,mul_zero] at e
    exact rotor_ne_zero hm.1 hn e
  let A := lin b (-a)
  let B := lin a b
  have hA : Form 1 A := lin_form _ _
  have hB : Form 1 B := lin_form _ _
  have hQ : Form (d+2) (A*B*D) := by
    rw [Nat.add_comm]
    exact (hA.mul hB).mul hD
  have hV : Form (d+2) (A^2*D) := by
    rw [Nat.add_comm,sq]
    exact (hA.mul hA).mul hD
  have he : A=rotor 1 B := (rotor_lin a b).symm
  have hh : energy (d+2) (A*B*D) ≤ pair (d+2) (rotor (d+2) P) (A^2*D) := by
    refine hm.double_variation hB he hQ hV (traceForm d D) ?_ ?_ ?_
    · intro x
      rw [e,Nat.add_comm d,sq,trace_mul (hB.mul hB) hD,trace_mul hB hB,sq]
    · intro x
      rw [Nat.add_comm d,trace_mul (hA.mul hB) hD,trace_mul hA hB]
    · intro x
      rw [Nat.add_comm d,sq,trace_mul (hA.mul hA) hD,trace_mul hA hA,sq]
  rw [e,pair_comm] at hh
  have ne : b*b- -a*a≠0 := by
    rw [neg_mul,sub_neg_eq_add,←sq,←sq]
    rcases h with h|h
    · exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)).ne'
    · exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)).ne'
  exact (independent_gap (Nat.add_le_add_right hD 2) hd ne).not_ge hh

theorem LocalMaximum.vertical_simple (hm : LocalMaximum d P) (hn : Nonconstant d P) (hd : 2≤d) :
    d≤(rotor d P).natDegree+1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hd
  by_contra! h
  have hv : Form k (rotor (k+2) P) := by unfold Form;omega
  apply hm.exclude_square hn (a := 1) (b := 0) (.inl one_ne_zero) hv
  simp [lin]

theorem LocalMaximum.no_repeated_affine (hm : LocalMaximum d P)
    (hn : Nonconstant d P) (hd : 2≤d) (a : ℝ) : ¬ (X-C a)^2 ∣ rotor d P := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hd
  rintro ⟨D,e⟩
  have hne := rotor_ne_zero hm.1 hn
  rw [e] at hne
  have hdeg : (rotor (k+2) P).natDegree≤k+2 := hm.1.rotor
  rw [e,natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne),natDegree_pow,
    natDegree_X_sub_C] at hdeg
  apply hm.exclude_square hn (a := -a) (b := 1) (.inr one_ne_zero)
    (show Form k D by unfold Form;omega)
  simpa only [lin,map_neg,map_one,mul_one,sub_eq_add_neg] using e

end
end StructureCompetition.BinaryForms
