module

public import O5QuadraticEnergy
public import O5QuadraticNonzero

@[expose] public section

/-! A uniform radial slope bound for the finite quadratic network.
This supplies a genuine unconditional global convergence range
through its original weight-decay parameter. -/
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionEnergy Finset Filter Set MeasureTheory
open scoped Topology Interval
namespace MAIS.O5Regular
noncomputable section
variable {G I : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]

omit [DecidableEq G] in
theorem softmax_tilt_radial_bound (z : G → ℝ) (label : G) :
    -Real.log (Fintype.card G) ≤ (∑ c, softmaxQ z c*z c)-z label := by
  let A := ∑ c, Real.exp (z c)
  let g : ℝ := Fintype.card G
  let w := softmaxQ z
  have hA : 0 < A := sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  have hg : 0 < g := Nat.cast_pos.mpr Fintype.card_pos
  have hw (c : G) : 0 < w c := div_pos (Real.exp_pos _) hA
  have hN : ∑ c, w c = 1 := softmaxQ_sum z
  have hAlog (c : G) : Real.log (1/(g*w c)) = Real.log A-z c-Real.log g := by
    rw [Real.log_div one_ne_zero (mul_pos hg (hw c)).ne',Real.log_one,
      Real.log_mul hg.ne' (hw c).ne']
    change 0-(Real.log g+Real.log (Real.exp (z c)/A)) = _
    rw [Real.log_div (Real.exp_pos _).ne' hA.ne',Real.log_exp]
    ring
  have hgterm (c : G) :
      w c * (Real.log A-z c-Real.log g) ≤ 1/g-w c := by
    rw [← hAlog]
    refine (mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (one_div_pos.mpr (mul_pos hg (hw c)))) (hw c).le).trans_eq ?_
    field_simp [(hw c).ne',hg.ne']
  have hS := sum_le_sum fun c (_ : c ∈ Finset.univ) => hgterm c
  have hR : (∑ c : G, (1/g-w c)) = 0 := by
    rw [sum_sub_distrib,hN]
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_one_div]
    change g/g-1=0
    rw [div_self hg.ne',sub_self]
  have hL : (∑ c, w c * (Real.log A-z c-Real.log g)) =
      Real.log A-(∑ c, w c*z c)-Real.log g := by
    simp_rw [mul_sub,sum_sub_distrib,← Finset.sum_mul,hN,one_mul]
  rw [hR,hL] at hS
  have hZ : z label ≤ Real.log A := by
    rw [← Real.log_exp (z label)]
    exact Real.log_le_log (Real.exp_pos _)
      (Finset.single_le_sum (fun c _ => (Real.exp_pos (z c)).le) (mem_univ _))
  change -Real.log g ≤ _
  linarith

omit [DecidableEq G] [DecidableEq I] in
theorem quadraticRadialData_lower (p : Params I G) :
    -3*Real.log (Fintype.card G) ≤ quadraticDataPartial p p := by
  classical
  let B := -3*Real.log (Fintype.card G)
  have h (a b : G) :
      B ≤ (∑ c, softmaxQ (quadraticLogits p a b) c * quadraticDLogits p p a b c) -
        quadraticDLogits p p a b (a*b) := by
    have hFact : (∑ c, softmaxQ (quadraticLogits p a b) c * (3*quadraticLogits p a b c)) =
        3*(∑ c, softmaxQ (quadraticLogits p a b) c * quadraticLogits p a b c) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    have hSame : (∑ c, softmaxQ (quadraticLogits p a b) c * quadraticDLogits p p a b c) =
        ∑ c, softmaxQ (quadraticLogits p a b) c * (3*quadraticLogits p a b c) :=
      Finset.sum_congr rfl fun c _ => congrArg (fun d => softmaxQ (quadraticLogits p a b) c * d)
        (quadraticDLogits_radial p a b c)
    rw [hSame,hFact,quadraticDLogits_radial p a b (a*b)]
    dsimp [B]
    linarith [softmax_tilt_radial_bound (quadraticLogits p a b) (a*b)]
  unfold quadraticDataPartial tableMean
  have hg : 0 < (Fintype.card G:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply (le_div_iff₀ (sq_pos_of_pos hg)).2
  calc
    B*(Fintype.card G:ℝ)^2 = ∑ _a : G, ∑ _b : G, B := by simp only [sum_const,card_univ,nsmul_eq_mul]; ring
    _ ≤ _ := sum_le_sum fun a _ => sum_le_sum fun b _ => h a b

theorem no_nonzero_quadratic_critical_of_large_decay {rate : ℝ} (hr : 0 < rate)
    (hLarge : 3*(24*(Fintype.card I:ℝ))^2*Real.log (Fintype.card G) < 8*rate^3)
    {p : Params I G} (hcrit : QuadraticCritical rate p) : p = 0 := by
  by_contra! hp
  let K := 24*(Fintype.card I:ℝ)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hpn := norm_pos_iff.mpr hp
  have hc (d : Params I G) : 0 = qDirection rate p d :=
    (hcrit d).unique (hasDerivAt_quadraticObjective rate p d)
  have hrad := hc p
  change 0 = quadraticDataPartial p p + 2*rate*euclideanCovector p p at hrad
  rw [euclideanCovector_apply_self] at hrad
  have hnorm : 2*rate*‖p‖^2 ≤ 3*Real.log (Fintype.card G) := by
    have hB := quadraticRadialData_lower p
    have hpSq := norm_sq_le_normSq p
    nlinarith only [hrad,hB,mul_le_mul_of_nonneg_left hpSq (by positivity : 0 ≤ 2*rate)]
  have hV : (2*rate) • p = -quadraticR p := by
    apply Prod.ext
    · funext i a
      have hU := hc (coordU i a)
      change 0 = _+2*rate*euclideanCovector p (coordU i a) at hU
      rw [(covector_basis p i a).1] at hU
      change 2*rate*p.1 i a = -quadraticDataPartial p (coordU i a)
      linarith
    · apply Prod.ext
      · funext i a
        have hU := hc (coordV i a)
        change 0 = _+2*rate*euclideanCovector p (coordV i a) at hU
        rw [(covector_basis p i a).2.1] at hU
        change 2*rate*p.2.1 i a = -quadraticDataPartial p (coordV i a)
        linarith
      · funext i a
        have hU := hc (coordW i a)
        change 0 = _+2*rate*euclideanCovector p (coordW i a) at hU
        rw [(covector_basis p i a).2.2] at hU
        change 2*rate*p.2.2 i a = -quadraticDataPartial p (coordW i a)
        linarith
  have hL := quadraticR_bound p
  rw [← norm_neg (quadraticR p),← hV,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2*rate)] at hL
  have hrateNorm : 2*rate ≤ K*‖p‖ := (mul_le_mul_iff_left₀ hpn).1 (by
    dsimp [K]
    nlinarith only [hL])
  have hp2 : (2*rate)^2 ≤ (K*‖p‖)^2 := pow_le_pow_left₀ (by positivity) hrateNorm 2
  have hQ := mul_le_mul_of_nonneg_left hp2 (by positivity : 0 ≤ 2*rate)
  have hR := mul_le_mul_of_nonneg_left hnorm (sq_nonneg K)
  exact (not_le_of_gt hLarge) (by
    change 8*rate^3 ≤ 3*K^2*Real.log (Fintype.card G)
    nlinarith only [hQ,hR])

end
end MAIS.O5Regular
#print axioms MAIS.O5Regular.quadraticRadialData_lower
#print axioms MAIS.O5Regular.no_nonzero_quadratic_critical_of_large_decay
