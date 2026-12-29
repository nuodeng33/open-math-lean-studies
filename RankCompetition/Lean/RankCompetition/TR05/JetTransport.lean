module

public import RankCompetition.TR05.JetFrame

/-!
Read every coefficient after a linear projection by evaluating the polynomial path.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial RankCompetition.TR05.Group
variable {K Q R I : Type} [Fintype K] [DecidableEq K] [Fintype R]
    (H : Chart K Q) (p : K → ℝ[X])

def ev (p : K → ℝ[X]) (t : ℝ) : K → ℝ := fun k => (p k).eval t

def transport (T : (R → ℝ) →ₗ[ℝ] (Q → ℝ)) (f : R → ℝ[X]) (q : Q) : ℝ[X] :=
  ∑ i, C (T (Pi.single i 1) q) * f i

theorem expand_unit (v : R → ℝ) : ∑ i, v i • (Pi.single i (1:ℝ) : R → ℝ) = v := by
  funext i
  simp [Finset.sum_apply,Pi.single_apply]

theorem ev_transport (T : (R → ℝ) →ₗ[ℝ] (Q → ℝ)) (f : R → ℝ[X]) (t : ℝ) :
    ev (transport T f) t = T (ev f t) := by
  conv_rhs => rw [← expand_unit (ev f t)]
  funext q
  simp only [transport,ev,eval_finsetSum,eval_mul,eval_C,map_sum,map_smul,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul]
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem terms_transport (T : (R → ℝ) →ₗ[ℝ] (Q → ℝ)) {f : R → ℝ[X]} {g : Q → ℝ[X]}
    (h : ∀ t, T (ev f t) = ev g t) (j : ℕ) :
    T (term f j) = term g j := by
  have hh : transport T f = g := by
    funext q
    apply Polynomial.funext
    exact fun t => congrFun ((ev_transport T f t).trans (h t)) q
  rw [← hh]
  conv_lhs => rw [← expand_unit (term f j)]
  funext q
  simp only [transport,term,finsetSum_coeff,coeff_C_mul,map_sum,map_smul,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul]
  exact sum_congr rfl fun i _ => mul_comm _ _

def diffPoly (v : K → ℝ) (q : Q) :=
  ∑ k, C (v k) * anglePoly H.mask p k q

omit [Fintype K] [DecidableEq K] in
theorem ev_base (t : ℝ) : ev (basePoly H.mask p) t = H.val (ev p t) := by
  funext q
  simp [basePoly,ev,Chart.val,Chart.m,eval_prod]

theorem ev_diff (v : K → ℝ) (t : ℝ) : ev (diffPoly H p v) t = H.der (ev p t) v := by
  funext q
  simp only [ev,diffPoly,eval_finsetSum,eval_mul,eval_C,anglePoly,
    mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter,eval_prod,Chart.der_apply,
    Chart.d,Chart.m]
  refine sum_congr rfl fun i _ => congrArg (v i * ·) ?_
  refine prod_congr ?_ (fun _ _ => rfl)
  ext k; simp

theorem diff_in {b : I → ℕ} (f : I → K → ℝ[X]) (i : I) (v : K → ℝ)
    {j : ℕ} (hj : j < b i) : term (diffPoly H (f i) v) j ∈ room H.mask f b := by
  have he : term (diffPoly H (f i) v) j =
      ∑ k, v k • term (anglePoly H.mask (f i) k) j := by
    funext q
    simp [term,diffPoly]
  rw [he]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (angle_in _ _ _ _ k hj)

theorem diff_single (k : K) : diffPoly H p (Pi.single k 1) = anglePoly H.mask p k := by
  funext q
  simp [diffPoly,Pi.single_apply]

end RankCompetition.TR05.Jet
