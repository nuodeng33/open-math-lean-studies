module

public import LogRank.NilBox

/-! Map ordered polynomial coefficients to the ordinary commutative polynomial and evaluate them there. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}


open MvPolynomial
variable [DecidableEq Z]
open Jet Matrix

def expo (a : Key Z d) : Z →₀ ℕ := Multiset.toFinsupp a.val

theorem expo_apply (a : Key Z d) (i : Z) : expo a i = a.val.count i := by
  rw [expo,Multiset.toFinsupp_apply,Multiset.coe_count]

theorem expo_perm {a c : Key Z d} (h : expo a = expo c) : a.val.Perm c.val :=
  Multiset.coe_eq_coe.mp (Multiset.toFinsupp.injective h)

theorem word_eq (l : List Z) :
    (l.map fun i => (X i : MvPolynomial Z ℝ)).prod =
      monomial (Multiset.toFinsupp (l : Multiset Z)) 1 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,ih]
    change X i * _ = monomial (Multiset.toFinsupp (i ::ₘ (l : Multiset Z))) 1
    rw [← Multiset.singleton_add,map_add,Multiset.toFinsupp_singleton,
      add_comm,monomial_add_single,pow_one,mul_comm]

variable [Fintype Z]

def ordinary (f : Key Z d → ℝ) : MvPolynomial Z ℝ :=
  ∑ a, C (f a) * (a.val.map fun i => (X i : MvPolynomial Z ℝ)).prod

theorem ordinary_coeff (f : Key Z d → ℝ) (m : Z →₀ ℕ) :
    (ordinary f).coeff m = ∑ a, if m = expo a then f a else 0 := by
  simp only [ordinary,coeff_sum,word_eq,C_mul_monomial,mul_one,coeff_monomial,expo]
  refine sum_congr rfl fun a _ => ?_
  congr 1

omit [Fintype Z] [DecidableEq Z] in
theorem eval_prod (z : Z → ℝ) (l : List Z) :
    MvPolynomial.eval z (l.map fun i => (X i : MvPolynomial Z ℝ)).prod =
      (l.map z).prod := by
  induction l <;> simp_all

omit [DecidableEq Z] in
theorem ordinary_eval (f : Key Z d → ℝ) (z : Z → ℝ) :
    MvPolynomial.eval z (ordinary f) = Jet.eval z ⬝ᵥ f := by
  simp only [ordinary,map_sum,map_mul,eval_C,eval_prod,dotProduct,Jet.eval]
  exact sum_congr rfl fun _ _ => mul_comm ..

omit [DecidableEq Z] in
theorem ordinary_product {f g : Key Z d → ℝ} {l : ℕ}
    (hf : DegreeLE f k) (hg : DegreeLE g l) (h : k+l ≤ d) :
    ordinary (concat f g) = ordinary f * ordinary g := by
  apply MvPolynomial.funext
  intro z
  rw [map_mul,ordinary_eval,ordinary_eval,ordinary_eval,concat_eval z hf hg h]

omit [DecidableEq Z] in
theorem ordinary_smul (c : ℝ) (f : Key Z d → ℝ) :
    ordinary (c • f) = C c * ordinary f := by
  apply MvPolynomial.funext
  intro z
  rw [map_mul,eval_C,ordinary_eval,ordinary_eval,dotProduct_smul,smul_eq_mul]

end LogRank.NilTest
