module

public import StructureCompetition.BinaryForms.ExcludePair
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! All complex zeros of the dehomogenized critical polynomial are real. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

variable {d e : ℕ} {P Q : ℝ[X]}

theorem complex_pair (z : ℂ) :
    X^2-C (2*z.re)*X+C (‖z‖^2) = lin (-z.re) 1^2 + lin z.im 0^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [lin,map_neg,map_zero,map_one,map_mul,map_add,map_ofNat]
  ring

theorem complex_pair_degree (z : ℂ) :
    (X^2-C (2*z.re)*X+C (‖z‖^2)).natDegree=2 := by
  simpa only [map_one,one_mul,map_neg,neg_mul,sub_eq_add_neg] using
    (natDegree_quadratic (a := (1:ℝ)) (b := -(2*z.re)) (c := ‖z‖^2) one_ne_zero)

theorem LocalMaximum.all_real (hm : LocalMaximum d P) (hn : Nonconstant d P) (hd : 2≤d)
    {z : ℂ} (hz : Polynomial.aeval z (rotor d P)=0) : z.im=0 := by
  by_contra h
  obtain ⟨D,he⟩ := quadratic_dvd_of_aeval_eq_zero_im_ne_zero _ hz h
  have hne := rotor_ne_zero hm.1 hn
  rw [he] at hne
  have hdeg : (rotor d P).natDegree ≤ d := hm.1.rotor
  rw [he,natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne),
    complex_pair_degree] at hdeg
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [complex_pair] at he
  exact hm.exclude_pair hn (a := -z.re) (b := 1) (c := z.im) (e := 0)
    (by simpa using h) (show Form k D by unfold Form;omega) he

theorem LocalMaximum.real_split (hm : LocalMaximum d P) (hn : Nonconstant d P) (hd : 2≤d) :
    (rotor d P).Splits := by
  apply Splits.of_splits_algebraMap (A := ℂ) (IsAlgClosed.splits _)
  intro z hz
  refine ⟨z.re,Complex.ext ?_ ?_⟩
  · exact Complex.ofReal_re z.re
  exact (Complex.ofReal_im z.re).trans (hm.all_real hn hd (mem_rootSet'.mp hz).2).symm

end
end StructureCompetition.BinaryForms
