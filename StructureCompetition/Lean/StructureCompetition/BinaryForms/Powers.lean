module

public import StructureCompetition.BinaryForms.Bombieri

/-! Powers of real linear forms reproduce point evaluations under the Bombieri inner product. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

variable {d e : ℕ} {P Q : ℝ[X]}

def lin (a b : ℝ) : ℝ[X] := X*C b+C a
def atom (d : ℕ) (a b : ℝ) := lin a b ^ d

theorem lin_form (a b : ℝ) : Form 1 (lin a b) := by
  unfold lin Form
  exact (natDegree_add_le _ _).trans (max_le
    ((natDegree_mul_C_le X b).trans (by simp)) (by simp))

theorem atom_form (d : ℕ) (a b : ℝ) : Form d (atom d a b) := by
  simpa only [Nat.mul_one,atom] using (lin_form a b).pow d

theorem atom_coeff (d j : ℕ) (a b : ℝ) :
    (atom d a b).coeff j = a^(d-j)*b^j*(d.choose j:ℝ) := by
  rw [atom,lin,add_pow,finsetSum_coeff]
  simp only [mul_pow,←C_eq_natCast,←C_pow,coeff_mul_C]
  rw [Finset.sum_eq_single j]
  · rw [coeff_X_pow_self]
    ring
  · intro i _ ne
    simp [coeff_X_pow,ne.symm]
  intro hj
  rw [Finset.mem_range] at hj
  rw [Nat.choose_eq_zero_of_lt (by omega : d<j),Nat.cast_zero,mul_zero]

theorem pair_atom (d : ℕ) (P : ℝ[X]) (a b : ℝ) :
    pair d P (atom d a b)=hom d P a b := by
  rw [pair,hom]
  apply Finset.sum_congr rfl
  intro j hj
  rw [atom_coeff]
  field_simp [(weight_pos d hj).ne']

theorem hom_atom (d : ℕ) (a b x y : ℝ) :
    hom d (atom d a b) x y=(a*x+b*y)^d := by
  rw [hom,add_comm (a*x),add_pow]
  apply Finset.sum_congr rfl
  intro j _
  rw [atom_coeff,mul_pow,mul_pow]
  ring

theorem hom_lin (a b x y : ℝ) : hom 1 (lin a b) x y=a*x+b*y := by
  simpa only [atom,pow_one] using hom_atom 1 a b x y

theorem energy_atom (d : ℕ) {a b : ℝ} (hu : a^2+b^2=1) : energy d (atom d a b)=1 := by
  rw [energy,pair_atom,hom_atom,←sq,←sq,hu,one_pow]

theorem hom_add (d : ℕ) (P Q : ℝ[X]) (x y : ℝ) :
    hom d (P+Q) x y=hom d P x y+hom d Q x y := by
  rw [←pair_atom,pair_add,pair_atom,pair_atom]

theorem hom_sub (d : ℕ) (P Q : ℝ[X]) (x y : ℝ) :
    hom d (P-Q) x y=hom d P x y-hom d Q x y := by
  rw [←pair_atom,pair_sub,pair_atom,pair_atom]

theorem hom_smul (d : ℕ) (P : ℝ[X]) (c x y : ℝ) : hom d (c • P) x y=c*hom d P x y := by
  rw [←pair_atom,pair_scale,pair_atom]

theorem hom_continuous (d : ℕ) (P : ℝ[X]) :
    Continuous (fun z : ℝ × ℝ => hom d P z.1 z.2) := by
  unfold hom
  fun_prop

theorem atom_distance (d : ℕ) (P : ℝ[X]) {a b : ℝ} (hu : a^2+b^2=1) (c : ℝ) :
    energy d (P-c • atom d a b) =
      energy d P-(hom d P a b)^2+(c-hom d P a b)^2 := by
  rw [energy_difference,energy_scale,pair_scale_right,pair_atom,energy_atom d hu]
  ring

theorem hom_bound (d : ℕ) (P : ℝ[X]) {a b : ℝ} (hu : a^2+b^2=1) :
    |hom d P a b|≤bombieri d P := by
  have he := energy_nonneg d (P - hom d P a b • atom d a b)
  rw [atom_distance _ _ hu,sub_self] at he
  apply (sq_le_sq₀ (abs_nonneg _) (show 0≤bombieri d P from Real.sqrt_nonneg _)).mp
  rw [sq_abs,bombieri_sq]
  linarith only [he]

end
end StructureCompetition.BinaryForms
