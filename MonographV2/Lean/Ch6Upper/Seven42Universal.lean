module

public import Ch6Upper.Seven42PolyCert

/-!
# Full-Degree Universal Realization for `SEVEN-42` (`seven_42.py`, pp. 120–121)

Combines `Ch6Upper.Seven42Model`, `Ch6Upper.Seven42PolyCert`, and
`Ch6Upper.Dyadic224.analytic_inverse_of_checkWeightedCert224` to prove:
1. `seven42_analytic_inverse`: local real-analytic right inverse of `seven42Map`
   on the `‖y - yStar42‖_∞ ≤ 2^-70` neighborhood of `X ^ 42`.
2. `universal_seven_42 : Spectra.Universal 7 42`.
3. `universal_eight_44 : Spectra.Universal 8 44`.
-/

@[expose] public section

namespace Ch6Upper.Seven42

open Polynomial MultiplicationBudget
open Ch6Upper.Dyadic224
set_option exponentiation.threshold 512

noncomputable section

def rho42 : ℝ := (2 : ℝ) ^ (-70 : ℤ)

private lemma listGetInt_wtInt42 (i : Fin 43) : listGetInt wtInt42 i.val = 1 := by
  fin_cases i <;> decide

/-- Local real-analytic right inverse of `seven42Map` on the `2^-70` neighborhood of `X^42`. -/
theorem seven42_analytic_inverse :
    ∃ ψ : VecN 43 → VecN 43,
      (∀ y : VecN 43, (∀ i : Fin 43, |y i - yStar42 i| ≤ rho42) →
        (∀ i : Fin 43, |ψ y i - z0_42 i| ≤ R42) ∧
        seven42Map (ψ y) = y ∧
        AnalyticAt ℝ ψ y ∧
        Function.Bijective (fderiv ℝ seven42Map (ψ y))) := by
  have hwt1 : ∀ i : Fin 43, ((listGetInt wtInt42 i.val : ℝ) / 1) = 1 := fun i => by
    rw [listGetInt_wtInt42 i]; norm_num
  have hcert := seven42_cert_ok
  have hnormDen : (0 : Int) < 1 := by decide
  have hetaDen : (0 : Int) < 1 := by decide
  have hdefDen : (0 : Int) < 1 := by decide
  have hnormNum : (0 : Int) ≤ normNum42 := by unfold normNum42 U224; positivity
  have hetaNum : (0 : Int) ≤ etaNum42 := by unfold etaNum42; positivity
  have hdefNum : (0 : Int) ≤ defNum42 := by unfold defNum42; positivity
  have hR : 0 < R42 := by unfold R42; positivity
  have hρ : 0 ≤ rho42 := by unfold rho42; positivity
  have hc1 : (defNum42 : ℝ) / (((1 : Int) : ℝ) * (U224R * U224R)) < 1 := by
    unfold defNum42 U224R
    norm_num
  have hbudget :
      (etaNum42 : ℝ) / (((1 : Int) : ℝ) * (U224R * U224R)) * 1 +
      ((normNum42 : ℝ) / (((1 : Int) : ℝ) * U224R) * 1) * rho42 <
      (1 - (defNum42 : ℝ) / (((1 : Int) : ℝ) * (U224R * U224R))) * R42 := by
    unfold etaNum42 normNum42 defNum42 U224 U224R R42 rho42
    norm_num
  have hAn : ∀ z : VecN 43,
      (∀ i : Fin 43, |z i - z0_42 i| ≤ R42 * ((listGetInt wtInt42 i.val : ℝ) / 1)) →
      AnalyticAt ℝ seven42Map z := fun z _ => seven42Map_analyticAt z
  have hCenterMem : ∀ i : Fin 43,
      (pGet centerRes42_val i.val).Mem (seven42Map z0_42 i - yStar42 i) := by
    intro i
    rw [← evalCenterRes42_eq]
    exact evalCenterRes42_sound i
  have hJacMem : ∀ z : VecN 43,
      (∀ i : Fin 43, |z i - z0_42 i| ≤ R42 * ((listGetInt wtInt42 i.val : ℝ) / 1)) →
      ∀ (k p : Fin 43),
        (pGet (listGetRowB224 jacCols42_val k.val) p.val).Mem
          ((fderiv ℝ seven42Map z (Pi.single k 1)) p) := by
    intro z hz k p
    have hz' : ∀ i : Fin 43, |z i - z0_42 i| ≤ R42 := fun i => by
      have hi := hz i
      rw [hwt1 i, mul_one] at hi
      exact hi
    have hget : listGetRowB224 jacCols42_val k.val = jacCols42_val[k.val]'(by simp [jacCols42_val]) := by
      fin_cases k <;> rfl
    rw [hget, ← evalJacCol42_box_eq k]
    exact evalBoxJac42_sound z hz' k p
  obtain ⟨ρ', ψ, hρ', hψ⟩ := analytic_inverse_of_checkWeightedCert224
    seven42Map z0_42 yStar42 Amat42 centerRes42_val jacCols42_val wtInt42 1 R42 rho42
    normNum42 1 etaNum42 1 defNum42 1
    hcert one_pos hnormDen hetaDen hdefDen hnormNum hetaNum hdefNum hR hρ hc1 hbudget
    hAn hCenterMem hJacMem
  refine ⟨ψ, fun y hy => ?_⟩
  obtain ⟨hstay, hmap, _, hbij, han⟩ := hψ y (fun j => lt_of_le_of_lt (hy j) hρ')
  refine ⟨fun i => ?_, hmap, han, hbij⟩
  have hi := (hstay i).le
  rw [hwt1 i, mul_one] at hi
  exact hi

/-- Seven multiplications compute every real univariate polynomial of exact degree `42`. -/
theorem universal_seven_42 : Spectra.Universal 7 42 := by
  obtain ⟨ψ, hψ⟩ := seven42_analytic_inverse
  have hε : 0 < rho42 := by unfold rho42; positivity
  intro p hp_deg
  have hp_ne : p ≠ 0 := by
    intro h0; subst h0; simp at hp_deg
  apply exact_coverage_of_local_monomial hε ?_ p hp_deg hp_ne
  intro q hq_deg hclose
  let vq : VecN 43 := fun i => q.coeff i.val
  have hvq : ∀ i : Fin 43, |vq i - yStar42 i| ≤ rho42 := by
    intro i
    have hci := hclose i.val (by omega)
    simpa [vq, yStar42, Polynomial.coeff_X_pow] using hci
  obtain ⟨_, hmap, _, _⟩ := hψ vq hvq
  have hpoly_eq : seven42Poly (ψ vq) = q := by
    ext k
    by_cases hk : k < 43
    · have hki := congrFun hmap ⟨k, hk⟩
      simpa [seven42Map, vq] using hki
    · have h1 : (seven42Poly (ψ vq)).coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt ((seven42Poly_natDegree_le (ψ vq)).trans_lt (by omega))
      have h2 : q.coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (hq_deg.trans_lt (by omega))
      rw [h1, h2]
  rw [← hpoly_eq]
  exact seven42Poly_computes (ψ vq)

private lemma mem_sup_left' {V : Space ℝ} {p q : ℝ[X]} (hp : p ∈ V) :
    p ∈ V ⊔ Submodule.span ℝ {q} :=
  Submodule.mem_sup_left hp

private lemma mem_sup_self' {V : Space ℝ} {q : ℝ[X]} :
    q ∈ V ⊔ Submodule.span ℝ {q} :=
  Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton q))

private lemma C_mul_mem' {V : Space ℝ} {c : ℝ} {p : ℝ[X]} (hp : p ∈ V) :
    C c * p ∈ V := by
  have h : C c * p = c • p := by simp [Polynomial.smul_eq_C_mul]
  rw [h]; exact V.smul_mem c hp

private lemma linComb3_mem' {V : Space ℝ} {c0 c1 c2 : ℝ} {b0 b1 b2 : ℝ[X]}
    (h0 : b0 ∈ V) (h1 : b1 ∈ V) (h2 : b2 ∈ V) :
    linComb3 c0 c1 c2 b0 b1 b2 ∈ V :=
  V.add_mem (V.add_mem (C_mul_mem' h0) (C_mul_mem' h1)) (C_mul_mem' h2)

private lemma linComb4_mem' {V : Space ℝ} {c0 c1 c2 c3 : ℝ} {b0 b1 b2 b3 : ℝ[X]}
    (h0 : b0 ∈ V) (h1 : b1 ∈ V) (h2 : b2 ∈ V) (h3 : b3 ∈ V) :
    linComb4 c0 c1 c2 c3 b0 b1 b2 b3 ∈ V :=
  V.add_mem (V.add_mem (V.add_mem (C_mul_mem' h0) (C_mul_mem' h1)) (C_mul_mem' h2)) (C_mul_mem' h3)

private lemma linComb6_mem' {V : Space ℝ} {c0 c1 c2 c3 c4 c5 : ℝ} {b0 b1 b2 b3 b4 b5 : ℝ[X]}
    (h0 : b0 ∈ V) (h1 : b1 ∈ V) (h2 : b2 ∈ V) (h3 : b3 ∈ V) (h4 : b4 ∈ V) (h5 : b5 ∈ V) :
    linComb6 c0 c1 c2 c3 c4 c5 b0 b1 b2 b3 b4 b5 ∈ V :=
  V.add_mem (V.add_mem (V.add_mem (V.add_mem (V.add_mem
    (C_mul_mem' h0) (C_mul_mem' h1)) (C_mul_mem' h2)) (C_mul_mem' h3)) (C_mul_mem' h4)) (C_mul_mem' h5)

/-- Extending the 7-multiplication chain of `seven42Poly z` with one extra gate `out_poly * X^2`
computes `seven42Poly z * X^2 + C c1 * X + C c0` in 8 multiplications. -/
theorem seven42Poly_mul_x2_computes (z : VecN 43) (c1 c0 : ℝ) :
    Computes (inputs ℝ) 8 (seven42Poly z * X ^ 2 + C c1 * X + C c0) := by
  let st := evalReal42 z
  have h1_0 : (1 : ℝ[X]) ∈ inputs ℝ := Submodule.subset_span (by simp)
  have hx_0 : st.x ∈ inputs ℝ := Submodule.subset_span (by simp [st, evalReal42])
  -- Gate 1: x2 = x * x
  refine Computes.gate hx_0 hx_0 ?_
  let V1 : Space ℝ := inputs ℝ ⊔ Submodule.span ℝ {st.x * st.x}
  have hx2_1 : st.x2 ∈ V1 := by
    have : st.x2 = st.x * st.x := by simp [st, evalReal42, sq]
    rw [this]; exact mem_sup_self'
  have h1_1 : (1 : ℝ[X]) ∈ V1 := mem_sup_left' h1_0
  have hx_1 : st.x ∈ V1 := mem_sup_left' hx_0
  -- Gate 2: c4 = x2 * (x2 + p0 * x)
  have hc4_r : st.x2 + C (st.p 0) * st.x ∈ V1 := V1.add_mem hx2_1 (C_mul_mem' hx_1)
  refine Computes.gate hx2_1 hc4_r ?_
  let V2 : Space ℝ := V1 ⊔ Submodule.span ℝ {st.x2 * (st.x2 + C (st.p 0) * st.x)}
  have hc4_2 : st.c4 ∈ V2 := mem_sup_self'
  have h1_2 : (1 : ℝ[X]) ∈ V2 := mem_sup_left' h1_1
  have hx_2 : st.x ∈ V2 := mem_sup_left' hx_1
  have hx2_2 : st.x2 ∈ V2 := mem_sup_left' hx2_1
  -- Gate 3: raw
  have hraw_l : st.c4 + C st.v * st.x ∈ V2 := V2.add_mem hc4_2 (C_mul_mem' hx_2)
  have hraw_r : st.x2 + C st.t * st.x ∈ V2 := V2.add_mem hx2_2 (C_mul_mem' hx_2)
  refine Computes.gate hraw_l hraw_r ?_
  let V3 : Space ℝ := V2 ⊔ Submodule.span ℝ {(st.c4 + C st.v * st.x) * (st.x2 + C st.t * st.x)}
  have hraw_3 : st.raw ∈ V3 := mem_sup_self'
  have h1_3 : (1 : ℝ[X]) ∈ V3 := mem_sup_left' h1_2
  have hx_3 : st.x ∈ V3 := mem_sup_left' hx_2
  have hx2_3 : st.x2 ∈ V3 := mem_sup_left' hx2_2
  have hc4_3 : st.c4 ∈ V3 := mem_sup_left' hc4_2
  have ht6_3 : st.t6 ∈ V3 := V3.sub_mem (V3.sub_mem hraw_3 (C_mul_mem' hc4_3)) (C_mul_mem' hx2_3)
  -- Gate 4: d_raw
  have hud_3 : st.u_d ∈ V3 := V3.add_mem ht6_3 (linComb3_mem' hx_3 hx2_3 hc4_3)
  have hvd_3 : st.v_d ∈ V3 := linComb3_mem' hx_3 hx2_3 hc4_3
  refine Computes.gate (V3.sub_mem hud_3 hvd_3) (V3.add_mem hud_3 hvd_3) ?_
  let V4 : Space ℝ := V3 ⊔ Submodule.span ℝ {(st.u_d - st.v_d) * (st.u_d + st.v_d)}
  have hdraw_4 : st.d_raw ∈ V4 := mem_sup_self'
  have h1_4 : (1 : ℝ[X]) ∈ V4 := mem_sup_left' h1_3
  have hx_4 : st.x ∈ V4 := mem_sup_left' hx_3
  have hx2_4 : st.x2 ∈ V4 := mem_sup_left' hx2_3
  have hc4_4 : st.c4 ∈ V4 := mem_sup_left' hc4_3
  have ht6_4 : st.t6 ∈ V4 := mem_sup_left' ht6_3
  have hd1_4 : st.d1 ∈ V4 := V4.sub_mem hdraw_4 (C_mul_mem' ht6_4)
  have hd2_4 : st.d2 ∈ V4 := V4.sub_mem hd1_4 (C_mul_mem' hc4_4)
  have hd3_4 : st.d3 ∈ V4 := V4.sub_mem hd2_4 (C_mul_mem' hx2_4)
  have hd4_4 : st.d4 ∈ V4 := V4.sub_mem hd3_4 (C_mul_mem' hx_4)
  have hd_4 : st.d ∈ V4 := V4.sub_mem hd4_4 (C_mul_mem' h1_4)
  -- Gate 5: p_poly
  have hup_4 : st.u_p ∈ V4 := V4.add_mem hd_4 (linComb4_mem' hx_4 hx2_4 hc4_4 ht6_4)
  have hvp_4 : st.v_p ∈ V4 := linComb4_mem' hx_4 hx2_4 hc4_4 ht6_4
  refine Computes.gate (V4.sub_mem hup_4 hvp_4) (V4.add_mem hup_4 hvp_4) ?_
  let V5 : Space ℝ := V4 ⊔ Submodule.span ℝ {(st.u_p - st.v_p) * (st.u_p + st.v_p)}
  have hp_5 : st.p_poly ∈ V5 := mem_sup_self'
  have h1_5 : (1 : ℝ[X]) ∈ V5 := mem_sup_left' h1_4
  have hx_5 : st.x ∈ V5 := mem_sup_left' hx_4
  have hx2_5 : st.x2 ∈ V5 := mem_sup_left' hx2_4
  have hc4_5 : st.c4 ∈ V5 := mem_sup_left' hc4_4
  have ht6_5 : st.t6 ∈ V5 := mem_sup_left' ht6_4
  have hd_5 : st.d ∈ V5 := mem_sup_left' hd_4
  -- Gate 6: q_poly
  have huq_5 : st.u_q ∈ V5 := V5.add_mem hd_5 (linComb4_mem' hx_5 hx2_5 hc4_5 ht6_5)
  have hvq_5 : st.v_q ∈ V5 := linComb4_mem' hx_5 hx2_5 hc4_5 ht6_5
  refine Computes.gate (V5.sub_mem huq_5 hvq_5) (V5.add_mem huq_5 hvq_5) ?_
  let V6 : Space ℝ := V5 ⊔ Submodule.span ℝ {(st.u_q - st.v_q) * (st.u_q + st.v_q)}
  have hq_6 : st.q_poly ∈ V6 := mem_sup_self'
  have h1_6 : (1 : ℝ[X]) ∈ V6 := mem_sup_left' h1_5
  have hx_6 : st.x ∈ V6 := mem_sup_left' hx_5
  have hx2_6 : st.x2 ∈ V6 := mem_sup_left' hx2_5
  have hc4_6 : st.c4 ∈ V6 := mem_sup_left' hc4_5
  have ht6_6 : st.t6 ∈ V6 := mem_sup_left' ht6_5
  have hd_6 : st.d ∈ V6 := mem_sup_left' hd_5
  have hp_6 : st.p_poly ∈ V6 := mem_sup_left' hp_5
  have hz_6 : st.z_poly ∈ V6 := V6.sub_mem hq_6 hp_6
  have hf_6 : st.f_poly ∈ V6 :=
    V6.add_mem (V6.add_mem hp_6 (C_mul_mem' hz_6)) (linComb6_mem' h1_6 hx_6 hx2_6 hc4_6 ht6_6 hd_6)
  have hg_6 : st.g_poly ∈ V6 :=
    V6.add_mem (C_mul_mem' hz_6) (linComb6_mem' h1_6 hx_6 hx2_6 hc4_6 ht6_6 hd_6)
  -- Gate 7: f_poly * g_poly
  refine Computes.gate hf_6 hg_6 ?_
  let V7 : Space ℝ := V6 ⊔ Submodule.span ℝ {st.f_poly * st.g_poly}
  have hfg_7 : st.f_poly * st.g_poly ∈ V7 := mem_sup_self'
  have h1_7 : (1 : ℝ[X]) ∈ V7 := mem_sup_left' h1_6
  have hx_7 : st.x ∈ V7 := mem_sup_left' hx_6
  have hx2_7 : st.x2 ∈ V7 := mem_sup_left' hx2_6
  have hc4_7 : st.c4 ∈ V7 := mem_sup_left' hc4_6
  have ht6_7 : st.t6 ∈ V7 := mem_sup_left' ht6_6
  have hd_7 : st.d ∈ V7 := mem_sup_left' hd_6
  have hout_7 : seven42Poly z ∈ V7 :=
    V7.add_mem hfg_7 (linComb6_mem' h1_7 hx_7 hx2_7 hc4_7 ht6_7 hd_7)
  -- Gate 8: (seven42Poly z) * X^2
  refine Computes.gate hout_7 hx2_7 ?_
  let V8 : Space ℝ := V7 ⊔ Submodule.span ℝ {seven42Poly z * st.x2}
  have hmul_8 : seven42Poly z * X ^ 2 ∈ V8 := mem_sup_self'
  have h1_8 : (1 : ℝ[X]) ∈ V8 := mem_sup_left' h1_7
  have hx_8 : X ∈ V8 := mem_sup_left' hx_7
  have hc0_8 : C c0 ∈ V8 := by simpa using C_mul_mem' (c := c0) h1_8
  exact Computes.finish (V8.add_mem (V8.add_mem hmul_8 (C_mul_mem' hx_8)) hc0_8)

/-- Eight multiplications compute every real univariate polynomial of exact degree `44`. -/
theorem universal_eight_44 : Spectra.Universal 8 44 := by
  obtain ⟨ψ, hψ⟩ := seven42_analytic_inverse
  have hε : 0 < rho42 := by unfold rho42; positivity
  intro p hp_deg
  have hp_ne : p ≠ 0 := by
    intro h0; subst h0; simp at hp_deg
  apply exact_coverage_of_local_monomial hε ?_ p hp_deg hp_ne
  intro q hq_deg hclose
  let vq : VecN 43 := fun i => q.coeff (i.val + 2)
  have hvq : ∀ i : Fin 43, |vq i - yStar42 i| ≤ rho42 := by
    intro i
    have hci := hclose (i.val + 2) (by omega)
    have hcoeff_eq : ((X : ℝ[X]) ^ 44).coeff (i.val + 2) = yStar42 i := by
      simp only [yStar42, Polynomial.coeff_X_pow]
      by_cases hi : i.val = 42 <;> simp [hi]
    rw [hcoeff_eq] at hci
    exact hci
  obtain ⟨_, hmap, _, _⟩ := hψ vq hvq
  have hpoly_eq : seven42Poly (ψ vq) * X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) = q := by
    ext k
    simp only [Polynomial.coeff_add, Polynomial.coeff_mul_X_pow', Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C]
    rcases k with _ | _ | k
    · simp
    · simp
    · simp only [show 2 ≤ k + 1 + 1 by omega, ↓reduceIte,
        show k + 1 + 1 - 2 = k by omega,
        show k + 1 + 1 ≠ 1 by omega, show k + 1 + 1 ≠ 0 by omega,
        mul_zero, add_zero]
      by_cases hk : k < 43
      · have hki := congrFun hmap ⟨k, hk⟩
        simpa [seven42Map, vq] using hki
      · have h1 : (seven42Poly (ψ vq)).coeff k = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt ((seven42Poly_natDegree_le (ψ vq)).trans_lt (by omega))
        have h2 : q.coeff (k + 1 + 1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (hq_deg.trans_lt (by omega))
        rw [h1, h2]
  rw [← hpoly_eq]
  exact seven42Poly_mul_x2_computes (ψ vq) (q.coeff 1) (q.coeff 0)

end

end Ch6Upper.Seven42
