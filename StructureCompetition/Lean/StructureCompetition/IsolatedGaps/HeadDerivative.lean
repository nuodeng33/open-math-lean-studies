module

public import StructureCompetition.IsolatedGaps.Smooth

/-! The two high coordinates of a null direction vanish at each certified point. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

lemma make_line {n : ℕ} (x v : Fin n → ℝ) (t : ℝ) :
    make (x+t • v) = make x + C t * make v := by
  simp only [make,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul,
    add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]

lemma fifth_line {l : Level} (x v : Space l) (t : ℝ) :
    fifth l (x+t • v) = fifth l x + t*fifth l v := by
  rw [fifth,fifth,fifth,Prod.snd_add,Prod.smul_snd,make_line,coeff_add,coeff_C_mul]

variable {l m : Level} {σ : Side} {v : ParamSpace l}

lemma high_deriv (x : ℝ) (σ : Side) :
    HasDerivAt (fun t : ℝ => newZ σ (1+t*x)) (-2*x) 0 := by
  have ht := (((hasDerivAt_id' (0:ℝ)).mul_const x).const_add 1).pow 2
  convert ht.neg.sub_const σ.code using 1
  · funext t
    rfl
  · norm_num

theorem high_vanishes (hm : m.height = l.height+3)
    (h : fderiv ℝ (targetMap l m σ) (basePoint l σ) v = 0) : v.1.1 = 0 := by
  have he := null_coefficient hm h (m.degree-2)
  have hu (t : ℝ) :
      (promoted l σ (basePoint l σ+t • v)).coeff (m.degree-2) = newZ σ (1+t*v.1.1) := by
    rw [(promoted_head hm σ _).2.1]
    simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul,(seed_decode l σ).1]
  simp_rw [hu] at he
  have ht := he.unique (high_deriv v.1.1 σ)
  linarith

theorem fifth_vanishes (hm : m.height = l.height+3)
    (h : fderiv ℝ (targetMap l m σ) (basePoint l σ) v = 0) : fifth l v.1 = 0 := by
  have hz := high_vanishes hm h
  have he := null_coefficient hm h (m.degree-5)
  have hu (t : ℝ) :
      (promoted l σ (basePoint l σ+t • v)).coeff (m.degree-5) =
        newG l σ 1 (parG l σ) + t*((1+1/(l.k:ℝ))*fifth l v.1) := by
    rw [(promoted_head hm σ _).2.2.2]
    simp only [Prod.fst_add,Prod.smul_fst,fifth_line,smul_eq_mul,hz,
      (seed_decode l σ).1,(seed_decode l σ).2,mul_zero,add_zero,newG_slope]
  simp_rw [hu] at he
  have ht := (((hasDerivAt_id' (0:ℝ)).mul_const
    ((1+1/(l.k:ℝ))*fifth l v.1)).const_add (newG l σ 1 (parG l σ)))
  rw [one_mul] at ht
  exact (mul_eq_zero.mp (ht.unique he)).resolve_left (newG_nonzero _).ne'

end

end StructureCompetition.IsolatedGaps
