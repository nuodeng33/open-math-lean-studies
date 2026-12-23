module

public import StructureCompetition.IsolatedGaps.HighBlocks

/-! Exact transport of the quartic and cubic plane through any invertible affine input change. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

variable {t a b : ℝ} {p q : ℝ[X]}

lemma slope_small (t : ℝ) : bounded (slopeLow t) 4 := slope_bound4 t

lemma quartic_coeff (t : ℝ) : (slopeQuartic t).coeff 4 = 1 ∧ (slopeQuartic t).coeff 3 = t := by
  simp only [slopeQuartic,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num

lemma slope_iff (t : ℝ) (p : ℝ[X]) :
    p ∈ slopeLow t ↔ p.natDegree ≤ 4 ∧ p.coeff 3 = t*p.coeff 4 := by
  constructor
  · intro hp
    have hh := slope_bound4 t _ hp
    obtain ⟨u,hu,r,rfl⟩ := mem_augment.mp hp
    have hd := program_degree program_first _ hu
    refine ⟨hh,?_⟩
    rw [coeff_add,coeff_add,smul_eq_C_mul,coeff_C_mul,coeff_C_mul,(quartic_coeff t).1,
      (quartic_coeff t).2,coeff_eq_zero_of_natDegree_lt (show u.natDegree < 3 by omega),
      coeff_eq_zero_of_natDegree_lt (show u.natDegree < 4 by omega)]
    ring
  rintro ⟨hd,hc⟩
  apply augmented_iff.mpr
  refine ⟨p.coeff 4,first_of_degree ?_⟩
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [coeff_sub,coeff_C_mul]
  rcases (show 4 < j ∨ j = 3 ∨ j = 4 by omega) with h|rfl|rfl
  · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt h),coeff_eq_zero_of_natDegree_lt
      ((slope_degree t).trans_lt h),mul_zero,sub_zero]
  · rw [hc,(quartic_coeff t).2,mul_comm,sub_self]
  rw [(quartic_coeff t).1,mul_one,sub_self]

theorem lift_low (ha : a ≠ 0) (b t : ℝ) (hp : p ∈ slopeLow ((4*b+t)/a)) :
    ∃ q ∈ slopeLow t, q.comp (affine a b) = p := by
  obtain ⟨hd,he⟩ := (slope_iff _ _).mp hp
  refine ⟨p.comp (affine a⁻¹ (-a⁻¹*b)),(slope_iff _ _).mpr ⟨?_,?_⟩,?_⟩
  · rwa [comp_degree p (inv_ne_zero ha)]
  · rw [top_affine hd,show 3=4-1 by decide,next_affine hd (by decide),show 4-1=3 by decide,he]
    norm_num
    field_simp
    ring
  rw [comp_assoc,compose_affine,inv_mul_cancel₀ ha,neg_mul,add_neg_cancel,affine_id,comp_X]

lemma coordinate_add (d : ℕ) (p q : ℝ[X]) :
    coordinates d (p+q) = coordinates d p + coordinates d q :=
  funext fun _ => coeff_add ..

lemma degree_add_small {d : ℕ} (hd : p.natDegree = d) (hn : 4 < d)
    (hq : q ∈ slopeLow t) : (p+q).natDegree = d :=
  (natDegree_add_eq_left_of_natDegree_lt
    (show q.natDegree < p.natDegree from ((slope_bound4 t _ hq).trans_lt hn).trans_eq hd.symm)).trans hd

end

end StructureCompetition.IsolatedGaps
