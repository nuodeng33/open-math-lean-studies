module

public import SignBudget.Parametric
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section

/-!
# Continuity of the optimal moment as the interval widths vary

The weights need not remain bounded. Polynomial interpolation in the width
controls a relative perturbation for every choice of weights at once.
-/

set_option autoImplicit false
open Polynomial Finset Filter Topology Set
open scoped Polynomial
noncomputable section
namespace SignBudget.Pencil.Family

variable {r : ℕ}

def widthDegree (F : Input r) := F.support.sup (fun a => (F.coeff a).natDegree)

def profile (F : Input r) (z : Fin r → ℝ) : ℝ[X] :=
  ∑ a ∈ F.support, C (monomialValue z a) * F.coeff a

theorem profile_degree (F : Input r) (z : Fin r → ℝ) :
    (profile F z).natDegree ≤ widthDegree F := by
  apply natDegree_sum_le_of_forall_le
  intro a ha
  exact (natDegree_C_mul_le _ _).trans
    (Finset.le_sup (f := fun a => (F.coeff a).natDegree) ha)

theorem profile_eval (F : Input r) (z : Fin r → ℝ) (x : ℝ) :
    (profile F z).eval x = MvPolynomial.eval z (fiber F x) := by
  rw [MvPolynomial.eval_eq',fiber]
  rw [Finset.sum_subset (MvPolynomial.support_map_subset (Polynomial.evalRingHom x) F)
    (fun a _ ha => by rw [MvPolynomial.notMem_support_iff.mp ha,zero_mul])]
  simp only [profile,eval_finsetSum,eval_mul,eval_C,MvPolynomial.coeff_map,
    Polynomial.coe_evalRingHom,monomialValue,mul_comm]

theorem modulus (n : ℕ) {a C₀ : ℝ} (ha : 0 < a) (_hc : 0 ≤ C₀) :
    ∃ K : ℝ → ℝ, Continuous K ∧ K a = 0 ∧
      ∀ (f : Poly), f.natDegree ≤ n → (∀ x ∈ Ioo 0 a, |f.eval x| ≤ C₀ * f.eval a) →
       ∀ y, |f.eval y - f.eval a| ≤ K y * f.eval a := by
  let S := Finset.range (n+1)
  let v (i : ℕ) := a / ((i:ℝ) + 2)
  have hv : Set.InjOn v S := by
    intro i _ j _ h
    unfold v at h
    field_simp at h
    exact_mod_cast (show (i:ℝ) = j by nlinarith)
  have hI (i : ℕ) : v i ∈ Ioo 0 a := by
    refine ⟨div_pos ha (by positivity), (div_lt_iff₀ (by positivity : (0:ℝ) < i+2)).mpr ?_⟩
    nlinarith [Nat.cast_nonneg (α := ℝ) i]
  let B := Lagrange.basis S v
  let K := fun y : ℝ => ∑ i ∈ S, C₀ * |(B i).eval y - (B i).eval a|
  refine ⟨K, continuous_finsetSum _ (fun i _ =>
    continuous_const.mul (((B i).continuous.sub continuous_const).abs)), by simp [K], ?_⟩
  intro f hd hb y
  have hdeg : f.degree < (S.card : WithBot ℕ) := by
    rw [show S.card = n+1 by simp [S]]
    exact f.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hd))
  have hf (x : ℝ) : f.eval x = ∑ i ∈ S, f.eval (v i) * (B i).eval x := by
    apply Eq.trans (congrArg (Polynomial.eval x) (Lagrange.eq_interpolate hv hdeg))
    simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul,eval_C,B]
  conv_lhs => rw [hf y, hf a, ← Finset.sum_sub_distrib]
  unfold K
  rw [Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [← mul_sub, abs_mul, mul_right_comm C₀]
  exact mul_le_mul_of_nonneg_right (hb _ (hI i)) (abs_nonneg _)

def best (m p : ℕ) (h : ℝ) := infVal (score m p (1-h))

theorem best_continuousAt (m p : ℕ) (hp : 0 < p) {a : ℝ} (ha : 0 < a) :
    ContinuousAt (best m p) a := by
  let N : ℝ := count (2^m) p * (2:ℝ)
  let F := momentFamily m p
  obtain ⟨K,hK,h0,hbound⟩ := modulus (widthDegree F) ha
    (show 0 ≤ N by unfold N; positivity)
  let G := fun (x : ℝ) (z : Fin (width m) → ℝ) => MvPolynomial.eval z (score m p (1-x))
  have hm (z : Fin (width m) → ℝ) (y : ℝ) :
      |G y z - G a z| ≤ K y * G a z := by
    have ht (x : ℝ) : (profile F z).eval x = G x z := by
      rw [profile_eval,momentFamily_fiber]
    rw [← ht,← ht]
    apply hbound _ (profile_degree _ _) _ _
    intro x hx
    rw [ht,ht,abs_of_nonneg (score_nonneg _ _ _ _)]
    unfold G
    rw [score_eval, score_eval]
    obtain ⟨ε,hε,hpow⟩ := fits_of_moment (2^m) p (show 1-a < 1 by linarith) hp
      (Compiler.readout_feasible (Compiler.slots m z) m).bound
    have hf : Fits (Compiler.readout X (Compiler.weights (Compiler.slots m z)) m)
        (1-x) ε := ⟨hε.1,fun t ht => hε.2 t ⟨by linarith [hx.2,ht.1],ht.2⟩⟩
    exact (moment_le _ _ (by linarith [hx.1]) hf).trans
      (mul_le_mul_of_nonneg_left hpow (by positivity))
  have hL : Tendsto (fun y => (1-K y)*best m p a) (𝓝 a) (𝓝 (best m p a)) := by
    simpa only [h0,sub_zero,one_mul] using
      ((tendsto_const_nhds (x := (1:ℝ))).sub (hK.continuousAt (x := a)).tendsto).mul_const (best m p a)
  have hU : Tendsto (fun y => (1+K y)*best m p a) (𝓝 a) (𝓝 (best m p a)) := by
    simpa only [h0,add_zero,one_mul] using
      ((tendsto_const_nhds (x := (1:ℝ))).add (hK.continuousAt (x := a)).tendsto).mul_const (best m p a)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU
  · filter_upwards [hK.continuousAt.eventually (gt_mem_nhds
      (show K a < 1 by rw [h0]; norm_num))] with y hy
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨z,rfl⟩
    exact (mul_le_mul_of_nonneg_left (infVal_le_eval (score_nonneg _ _ _) z)
      (sub_nonneg.mpr hy.le)).trans
      (show (1-K y)*G a z ≤ G y z by linarith [(abs_le.mp (hm z y)).1])
  · filter_upwards [hK.continuousAt.eventually (lt_mem_nhds
      (show -1 < K a by rw [h0]; norm_num))] with y hy
    have hk : 0 < 1+K y := by linarith
    rw [mul_comm,← div_le_iff₀ hk]
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨z,rfl⟩
    rw [div_le_iff₀ hk]
    exact (infVal_le_eval (score_nonneg _ _ _) z).trans
      (show G y z ≤ G a z * (1+K y) by linarith [(abs_le.mp (hm z y)).2])

end SignBudget.Pencil.Family
