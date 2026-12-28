module

public import StructureCompetition.Angular.Presentations

/-! Direct construction of homogeneous maps from their coefficient rows, without restrictions on the leading coefficient. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

open Polynomial
open scoped Polynomial

variable {d j : ℕ} {f g : ℂ → ℂ}

theorem Planar.add (h : Planar d f) (k : Planar d g) : Planar d (fun z => f z+g z) := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨q,hq,rfl⟩ := k
  refine ⟨p+q,natDegree_add_le _ _ |>.trans (max_le hp hq),?_⟩
  funext z
  simp only [evaluate,coeff_add,add_mul,Finset.sum_add_distrib]

theorem Planar.monomial (d : ℕ) (a : ℂ) (hj : j≤d) :
    Planar d (fun z => a*(z.re:ℂ)^(d-j)*(z.im:ℂ)^j) := by
  refine ⟨C a*X^j,(natDegree_C_mul_le ..).trans ((natDegree_X_pow _).trans_le hj),?_⟩
  funext z
  rw [evaluate,Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))]
  · rw [coeff_C_mul_X_pow,ite_eq_left rfl]
  intro i _ hi
  rw [coeff_C_mul_X_pow,ite_eq_right hi,zero_mul,zero_mul]

theorem Planar.zero (d : ℕ) : Planar d (fun _ => 0) := by
  exact ⟨0,by simp,funext fun _ => by simp [evaluate]⟩

theorem Planar.at_column (d : ℕ) (a : ℂ) (hj : j≤d) :
    Planar d (fun z => a*((z.re^(d-j)*z.im^j:ℝ):ℂ)) := by
  simpa only [Complex.ofReal_mul,Complex.ofReal_pow,mul_assoc] using monomial d a hj

theorem Planar.postmul (h : Planar d f) (a : ℂ) : Planar d (fun z => a*f z) := by
  obtain ⟨p,hp,rfl⟩ := h
  refine ⟨C a*p,(natDegree_C_mul_le ..).trans hp,?_⟩
  funext z
  simp only [evaluate,coeff_C_mul,mul_assoc,Finset.mul_sum]

end
end StructureCompetition.Angular
