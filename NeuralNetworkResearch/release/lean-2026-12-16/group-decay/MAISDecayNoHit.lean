import MAISDecayDescent

/-! Quantitative control through finite time, including near zero. -/
namespace MAIS.Decay
noncomputable section
open Filter Topology Set MeasureTheory

private theorem scalar_logit (u v w : ℝ) :
    Real.sqrt 2 * |w * max 0 (u+v)| ≤ u^2 + v^2 + w^2 := by
  by_cases h : 0 ≤ u + v
  · rw [max_eq_right h,abs_mul,abs_of_nonneg h]
    have hid : 4 * (u^2 + v^2 + w^2 - Real.sqrt 2 * (|w| * (u+v))) =
        (2 * |w| - Real.sqrt 2 * (u+v))^2 + 2 * (u-v)^2 := by
      rw [sub_sq, mul_pow, sq_abs, mul_pow, Real.sq_sqrt (by norm_num)]
      ring
    linarith only [hid,sq_nonneg (2 * |w| - Real.sqrt 2 * (u+v)),sq_nonneg (u-v)]
  · rw [max_eq_left (not_le.mp h).le,mul_zero,abs_zero,mul_zero]
    positivity

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι]

omit [Group G] in
theorem logit_radius (z : Weights ι G) (a b c : G) :
    Real.sqrt 2 * |networkLogits z.1 z.2.1 z.2.2 a b c| ≤ sizeSq z := by
  have hc (f : G → ℝ) (i : G) : f i ^ 2 ≤ sqNorm f :=
    Finset.single_le_sum (f := fun a => f a ^ 2) (fun j _ => sq_nonneg (f j)) (Finset.mem_univ i)
  unfold networkLogits sizeSq networkSqNorm
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (Real.sqrt_nonneg _)).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (scalar_logit _ _ _).trans
    (add_le_add (add_le_add (hc _ a) (hc _ b)) (hc _ c))

open private MAIS.Decay.tableMean_const MAIS.Decay.tableMean_mono from MAISDecayObjective

theorem radial_upper (r : ℝ) (z : Weights ι G) :
    radialPair r z ≤ 2 * (2+r) * sizeSq z := by
  let L := networkLogits z.1 z.2.1 z.2.2
  have hl (a b c : G) : |L a b c| ≤ sizeSq z :=
    (le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_sqrt.mpr (by norm_num))).trans
      (logit_radius z a b c)
  have hr (a b : G) : radialCE (L a b) (a*b) ≤ 2 * sizeSq z := by
    have he : (∑ c, Real.exp (L a b c) * L a b c) / (∑ c, Real.exp (L a b c)) ≤
        sizeSq z := by
      rw [div_le_iff₀ (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty),
        mul_comm,Finset.sum_mul]
      exact Finset.sum_le_sum fun c _ =>
        mul_le_mul_of_nonneg_left (abs_le.mp (hl a b c)).2 (Real.exp_pos _).le
    unfold radialCE
    linarith only [he,(abs_le.mp (hl a b (a*b))).1]
  have hh := MAIS.Decay.tableMean_mono hr
  rw [MAIS.Decay.tableMean_const] at hh
  unfold radialPair sizeSq
  unfold L sizeSq at hh
  linarith only [hh]

variable {r : ℝ} {x v : ℝ → Weights ι G}

/-- A complete trajectory cannot hit the origin in finite time, with an
explicit lower envelope independent of the active chambers. -/
theorem IsClarkeFlow.no_hit (h : IsClarkeFlow r x v) (h0 : 0 < sizeSq (x 0))
    (t : ℝ) (ht : 0 ≤ t) : 0 < sizeSq (x t) := by
  let d := 4 * (2+r)
  have H : MonotoneOn (fun s => sizeSq (x s) * Real.exp (d*s)) (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s =>
      (-2*radialPair r (x s))*Real.exp (d*s) + sizeSq (x s)*(Real.exp (d*s)*d))
      (convex_Ici _) ((sizeSq_continuous.comp_continuousOn h.cont).mul
        (show Continuous (fun s => Real.exp (d*s)) by fun_prop).continuousOn)
    · intro s hs
      rw [interior_Ici] at hs
      have he : HasDerivAt (fun z => Real.exp (d*z)) (Real.exp (d*s)*d) s := by
        simpa using ((hasDerivAt_id s).const_mul d).exp
      exact ((h.squared_deriv hs).mul he).hasDerivWithinAt
    · intro s _
      have he := mul_le_mul_of_nonneg_right (radial_upper r (x s)) (Real.exp_pos (d*s)).le
      unfold d at *
      linarith only [he]
  have hh := H (left_mem_Ici (a := (0:ℝ))) ht ht
  simp only [mul_zero,Real.exp_zero,mul_one] at hh
  exact pos_of_mul_pos_left (h0.trans_le hh) (Real.exp_pos _).le

omit [Group G] in
theorem parameterPair_CS (x y : Weights ι G) (hx : 0 < sizeSq x) :
    parameterPair y x ^ 2 ≤ sizeSq y * sizeSq x := by
  have hn : 0 ≤ sizeSq (sizeSq x • y - parameterPair y x • x) := sizeSq_nonneg _
  suffices he : sizeSq (sizeSq x • y - parameterPair y x • x) =
      sizeSq x * (sizeSq y * sizeSq x - parameterPair y x ^ 2) by
    rw [he] at hn
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hn hx)
  have hs (a b : ℝ) : sizeSq (a • y - b • x) =
      a^2 * sizeSq y - 2*a*b * parameterPair y x + b^2 * sizeSq x := by
    simp only [sizeSq,networkSqNorm,parameterSqNorm,sqNorm,parameterPair,Prod.fst_sub,Prod.snd_sub,
      Prod.smul_fst,Prod.smul_snd,Pi.sub_apply,Pi.smul_apply,smul_eq_mul, Finset.mul_sum,
      mul_add, ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hs]
  ring

#print axioms logit_radius
#print axioms IsClarkeFlow.no_hit
#print axioms parameterPair_CS
end
end MAIS.Decay
