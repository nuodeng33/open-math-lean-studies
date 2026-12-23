module

public import StructureCompetition.IsolatedGaps.HeadDerivative

/-! Once the distinguished rows are fixed, each line in parameter space gives an exact quadratic. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

variable {l m : Level} {σ : Side} {v : ParamSpace l}

lemma prefix_constant (hz : v.1.1 = 0) (hg : fifth l v.1 = 0) (σ : Side) (t : ℝ) :
    chosenP l σ (basePoint l σ + t • v).1 = witnessPrefix l σ := by
  simp only [chosenP,Prod.fst_add,Prod.smul_fst,smul_eq_mul,hz,fifth_line,hg,mul_zero,
    add_zero,(seed_decode l σ).1,(seed_decode l σ).2,witnessPrefix]

lemma seed_variation (hz : v.1.1 = 0) (σ : Side) (t : ℝ) :
    encode l 1 (basePoint l σ + t • v).1 = seedQ l σ + C t * make v.1.2 := by
  have he : encode l 1 (basePoint l σ).1 = seedQ l σ := (seed_head l σ).encode_decode
  rw [← he]
  simp only [encode,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    hz,mul_zero,add_zero,make_line,add_assoc]

def direction (l : Level) (σ : Side) (v : ParamSpace l) :=
  make v.1.2 * seedD l σ + seedQ l σ * combination (dColumn (witnessPrefix l σ)) v.2
    + combination (wColumn l (witnessPrefix l σ)) v.2

def quadratic (l : Level) (σ : Side) (v : ParamSpace l) :=
  make v.1.2 * combination (dColumn (witnessPrefix l σ)) v.2

theorem promote_line (hz : v.1.1 = 0) (hg : fifth l v.1 = 0) (σ : Side) (t : ℝ) :
    promoted l σ (basePoint l σ + t • v) = seedQ l σ * seedD l σ +
      C t * direction l σ v + C (t^2) * quadratic l σ v := by
  rw [promoted,prefix_constant hz hg,seed_variation hz,Prod.snd_add,Prod.smul_snd,
    show (basePoint l σ).2 = 0 by rfl,factor,extraRead,combination_linear,combination_linear,
    combination_zero,combination_zero,show initialD (witnessPrefix l σ) = seedD l σ by rfl,direction,quadratic,map_pow]
  ring

lemma quadratic_deriv (a b c : ℝ) :
    HasDerivAt (fun t : ℝ => a+t*b+t^2*c) b 0 := by
  have hh := hasDerivAt_id' (0:ℝ)
  convert ((hh.mul_const b).const_add a).add ((hh.pow 2).mul_const c) using 1
  norm_num

theorem kernel_direction (hm : m.height = l.height+3)
    (h : fderiv ℝ (targetMap l m σ) (basePoint l σ) v = 0) :
    direction l σ v = 0 := by
  ext i
  have he := null_coefficient hm h i
  simp only [promote_line (high_vanishes hm h) (fifth_vanishes hm h),coeff_add,coeff_C_mul] at he
  rw [coeff_zero]
  exact (quadratic_deriv ((seedQ l σ * seedD l σ).coeff i) ((direction l σ v).coeff i)
    ((quadratic l σ v).coeff i)).unique he

end

end StructureCompetition.IsolatedGaps
