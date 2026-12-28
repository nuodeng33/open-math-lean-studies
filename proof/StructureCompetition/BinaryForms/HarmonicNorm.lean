module

public import StructureCompetition.BinaryForms.Harmonic

/-! Exact harmonic pairings and the strict energy gap over the radial orbit in even degrees at least four. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d n : ℕ}

theorem alternating_choose (hd : 0<d) :
    ∑ j ∈ Finset.range (d+1), (-1:ℝ)^j * d.choose j = 0 := by
  simpa only [neg_add_cancel,zero_pow hd.ne',one_pow,mul_one] using
    (add_pow (-1:ℝ) 1 d).symm

theorem wave_pair (hd : 0<d) (a b : ℝ) :
    2 * pair d (wave d a) (wave d b)=cos (a-b)*2^d := by
  have hu : ∑ j ∈ Finset.range (d+1), (d.choose j:ℝ)=2^d := by
    exact_mod_cast Nat.sum_range_choose d
  rw [pair,Finset.mul_sum]
  calc
    _ = ∑ j ∈ Finset.range (d+1),
        (cos (a-b)*d.choose j + cos (a+b)*((-1:ℝ)^j*d.choose j)) := by
      apply Finset.sum_congr rfl
      intro j hj
      have he := two_mul_cos_mul_cos (a+j*(π/2)) (b+j*(π/2))
      rw [show a+j*(π/2)-(b+j*(π/2))=a-b by ring,
        show a+j*(π/2)+(b+j*(π/2))=a+b+j*π by ring,cos_add_nat_mul_pi] at he
      rw [wave_coeff,wave_coeff,mul_mul_mul_comm,mul_div_assoc,
        mul_div_cancel_right₀ _ (weight_pos d hj).ne']
      linarith only [congrArg (fun z : ℝ => z*(d.choose j:ℝ)) he]
    _ = _ := by
      rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,hu,
        alternating_choose hd,mul_zero,add_zero]

theorem wave_energy (hd : 0<d) (a : ℝ) :
    energy d (wave d a)=2^(d-1) := by
  apply mul_left_cancel₀ (by norm_num : (2:ℝ)≠0)
  rw [energy,wave_pair hd,sub_self,cos_zero,one_mul,←pow_succ',
    Nat.sub_add_cancel hd]

theorem wave_ratio (hd : 0<d) (a : ℝ) :
    ratio d (wave d a)^2=1/2^(d-1) := by
  rw [ratio_sq,wave_spectral hd,wave_energy hd,one_pow]

theorem wave_contacts (d : ℕ) (a t : ℝ) :
    Active d (wave d a) t ↔ ∃ j : ℤ, (j:ℝ)*π=a+d*t := by
  rw [Active,wave_trace,abs_cos_eq_one_iff]

theorem radial_gap (hn : 2≤n) (a : ℝ) :
    energy (2*n) (radial n)<energy (2*n) (wave (2*n) a) := by
  have h : 0<2*n := by omega
  have hc : 2<(Nat.centralBinom n:ℝ) := by
    exact_mod_cast Nat.centralBinom_strictMono (show 1<n from hn)
  rw [radial_energy,wave_energy h,div_lt_iff₀ (by positivity)]
  conv_lhs => rw [←Nat.sub_add_cancel h,pow_succ]
  exact mul_lt_mul_of_pos_left hc (by positivity)

theorem radial_exception (hn : 2≤n) :
    (StrictMaximum (2*n) (radial n) ∧ ¬GlobalMaximum (2*n) (radial n)) ∧
    (StrictMaximum (2*n) (-radial n) ∧ ¬GlobalMaximum (2*n) (-radial n)) := by
  have he := (radial_gap hn 0).not_ge
  refine ⟨⟨radial_strict n,fun h => he (h.2.2 _ (wave_form _ _) (wave_feasible _ _))⟩,
    (radial_strict n).neg,fun h => he ?_⟩
  rw [←energy_neg (2*n) (radial n)]
  exact h.2.2 _ (wave_form _ _) (wave_feasible _ _)

end
end StructureCompetition.BinaryForms
