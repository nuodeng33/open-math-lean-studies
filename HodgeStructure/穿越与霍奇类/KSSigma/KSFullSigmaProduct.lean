import KSFullThetaAll
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn

namespace KSDegree
open Complex Real Filter Set
noncomputable section

def c : ℂ := 2*Real.pi*I
def e (z : ℂ) := Complex.exp (c*z)
def q := e I

theorem nz : c ≠ 0 := mul_ne_zero
  (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero

theorem eUnit (z : ℂ) : e z ≠ 0 := Complex.exp_ne_zero _

theorem eAdd (z w : ℂ) : e (z+w) = e z * e w := by
  simp only [e,mul_add,Complex.exp_add]

theorem eLattice (z : ℂ) : e z = 1 ↔ ∃ a : ℤ, z = a := by
  rw [e,Complex.exp_eq_one_iff]
  apply exists_congr
  intro a
  rw [mul_comm (a:ℂ)]
  exact mul_right_inj' nz

theorem eInt (a : ℤ) : e a = 1 := (eLattice _).mpr ⟨a,rfl⟩

theorem qSmall : ‖q‖ < 1 := by
  rw [q,e,Complex.norm_exp,Real.exp_lt_one_iff]
  simp [c]
  exact Real.pi_pos

theorem ePower (z : ℂ) (n : ℕ) : e (z+n*I) = e z * q^n := by
  rw [eAdd]
  unfold q e
  rw [←Complex.exp_natCast_mul]
  congr 2
  ring

def term (n : ℕ) (z : ℂ) := 1-e z*q^n
def first (z : ℂ) := ∏' n, term n z

theorem bound (z : ℂ) : Summable (fun n : ℕ => ‖e z * q^n‖) := by
  simpa only [norm_mul,norm_pow] using
    (summable_geometric_of_lt_one (norm_nonneg q) qSmall).mul_left ‖e z‖

theorem terms (z : ℂ) : Multipliable (fun n => term n z) :=
  multipliable_one_sub_of_summable (bound z)

theorem uniform :
    HasProdLocallyUniformlyOn term first univ := by
  apply hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ
  intro K _ h
  rcases K.eq_empty_or_nonempty with hK|hK
  · simpa [hasProdUniformlyOn_iff_tendstoUniformlyOn,hK] using tendstoUniformlyOn_empty
  obtain ⟨a,_,m⟩ := h.exists_isMaxOn hK
    (show ContinuousOn (fun z => ‖e z‖) K by unfold e;fun_prop)
  unfold first term
  simp only [sub_eq_add_neg]
  refine Summable.hasProdUniformlyOn_nat_one_add h (bound a) (.of_forall ?_) ?_
  · intro n z hz
    rw [norm_neg,norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (m hz) (norm_nonneg _)
  intro n
  unfold e
  fun_prop

theorem firstEntire : Differentiable ℂ first := by
  apply differentiableOn_univ.mp
  refine uniform.differentiableOn (.of_forall fun _ => ?_) isOpen_univ
  simpa [Finset.prod_fn] using
    DifferentiableOn.finsetProd (fun n _ => show DifferentiableOn ℂ (term n) univ by
      unfold term e;fun_prop)

theorem root (z : ℂ) (h : first z = 0) : ∃ n : ℕ, ∃ a : ℤ, z+n*I = a := by
  by_contra! he
  have k : ∀ n : ℕ, 1 + -(e z*q^n) ≠ 0 := by
    intro n t
    have a : e (z+n*I) = 1 := by
      rw [ePower]
      exact (sub_eq_zero.mp t).symm
    obtain ⟨i,hi⟩ := (eLattice _).mp a
    exact he n i hi
  have p := tprod_one_add_ne_zero_of_summable k (by simpa using bound z)
  exact p h

theorem split (z : ℂ) : first z = (1-e z) * first (z+I) := by
  have h : (fun n : ℕ => term (n+1) z) = fun n => term n (z+I) := by
    funext n
    simp only [term,pow_succ',eAdd,q,mul_assoc]
  have p : Multipliable (fun n : ℕ => term (n+1) z) := h.symm ▸ terms (z+I)
  have t := tprod_eq_zero_mul' (f:=fun n => term n z) p
  rw [h,show term 0 z = 1-e z by simp [term]] at t
  exact t

end
end KSDegree