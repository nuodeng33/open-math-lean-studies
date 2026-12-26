module

public import RankCompetition.NR01.FluxField
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Ring

/-! Both real partial derivatives of the fields used in the strip identities. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RankCompetition.NR01.Flux

theorem f1_du (u v : ℝ) : HasDerivAt (fun t => f1 t v) (f1u u v) u := by
  have hu := hasDerivAt_id u
  have hv := hasDerivAt_const u v
  convert ((((((((hasDerivAt_const u (-418:ℝ)).fun_mul hu).fun_add
    ((((hasDerivAt_const u (27:ℝ)).fun_mul hu).fun_mul hv))).fun_add
    ((((hasDerivAt_const u (76:ℝ)).fun_mul hu).fun_mul (hv.fun_pow 2)))).fun_sub
    ((((hasDerivAt_const u (272:ℝ)).fun_mul hu).fun_mul (hv.fun_pow 3)))).fun_add
    (((hasDerivAt_const u (459:ℝ)).fun_mul (hu.fun_pow 3)))).fun_sub
    ((((hasDerivAt_const u (421:ℝ)).fun_mul (hu.fun_pow 3)).fun_mul hv)))).div_const 750 using 1
  · rfl
  unfold f1u
  simp only [id_eq]
  ring

theorem f1_dv (u v : ℝ) : HasDerivAt (fun t => f1 u t) (f1v u v) v := by
  have hu := hasDerivAt_const v u
  have hv := hasDerivAt_id v
  convert ((((((((hasDerivAt_const v (-418:ℝ)).fun_mul hu).fun_add
    ((((hasDerivAt_const v (27:ℝ)).fun_mul hu).fun_mul hv))).fun_add
    ((((hasDerivAt_const v (76:ℝ)).fun_mul hu).fun_mul (hv.fun_pow 2)))).fun_sub
    ((((hasDerivAt_const v (272:ℝ)).fun_mul hu).fun_mul (hv.fun_pow 3)))).fun_add
    (((hasDerivAt_const v (459:ℝ)).fun_mul (hu.fun_pow 3)))).fun_sub
    ((((hasDerivAt_const v (421:ℝ)).fun_mul (hu.fun_pow 3)).fun_mul hv)))).div_const 750 using 1
  · rfl
  unfold f1v
  simp only [id_eq]
  ring

theorem f2_du (u v : ℝ) : HasDerivAt (fun t => f2 t v) (f2u u v) u := by
  have hu := hasDerivAt_id u
  have hv := hasDerivAt_const u v
  convert ((((((((hasDerivAt_const u (22:ℝ)).fun_sub
    (((hasDerivAt_const u (44:ℝ)).fun_mul (hv.fun_pow 2)))).fun_add
    (((hasDerivAt_const u (22:ℝ)).fun_mul (hv.fun_pow 4)))).fun_add
    (((hasDerivAt_const u (1030:ℝ)).fun_mul (hu.fun_pow 2)))).fun_sub
    ((((hasDerivAt_const u (22:ℝ)).fun_mul (hu.fun_pow 2)).fun_mul hv))).fun_sub
    ((((hasDerivAt_const u (491:ℝ)).fun_mul (hu.fun_pow 2)).fun_mul (hv.fun_pow 2)))).fun_sub
    (((hasDerivAt_const u (210:ℝ)).fun_mul (hu.fun_pow 4))))).div_const 750 using 1
  · rfl
  unfold f2u
  simp only [id_eq]
  ring

theorem f2_dv (u v : ℝ) : HasDerivAt (fun t => f2 u t) (f2v u v) v := by
  have hu := hasDerivAt_const v u
  have hv := hasDerivAt_id v
  convert ((((((((hasDerivAt_const v (22:ℝ)).fun_sub
    (((hasDerivAt_const v (44:ℝ)).fun_mul (hv.fun_pow 2)))).fun_add
    (((hasDerivAt_const v (22:ℝ)).fun_mul (hv.fun_pow 4)))).fun_add
    (((hasDerivAt_const v (1030:ℝ)).fun_mul (hu.fun_pow 2)))).fun_sub
    ((((hasDerivAt_const v (22:ℝ)).fun_mul (hu.fun_pow 2)).fun_mul hv))).fun_sub
    ((((hasDerivAt_const v (491:ℝ)).fun_mul (hu.fun_pow 2)).fun_mul (hv.fun_pow 2)))).fun_sub
    (((hasDerivAt_const v (210:ℝ)).fun_mul (hu.fun_pow 4))))).div_const 750 using 1
  · rfl
  unfold f2v
  simp only [id_eq]
  ring

theorem g1_du (u v : ℝ) : HasDerivAt (fun t => g1 t v) (g1u u v) u := by
  have hu := hasDerivAt_id u
  have hv := hasDerivAt_const u v
  convert ((((((((((hasDerivAt_const u (140:ℝ)).fun_sub
    (((hasDerivAt_const u (103:ℝ)).fun_mul hv))).fun_sub
    (((hasDerivAt_const u (568:ℝ)).fun_mul (hv.fun_pow 2)))).fun_sub
    (((hasDerivAt_const u (142:ℝ)).fun_mul (hv.fun_pow 3)))).fun_add
    (((hasDerivAt_const u (86:ℝ)).fun_mul (hv.fun_pow 4)))).fun_sub
    (((hasDerivAt_const u (157:ℝ)).fun_mul (hu.fun_pow 2)))).fun_sub
    ((((hasDerivAt_const u (366:ℝ)).fun_mul (hu.fun_pow 2)).fun_mul hv))).fun_add
    ((((hasDerivAt_const u (697:ℝ)).fun_mul (hu.fun_pow 2)).fun_mul (hv.fun_pow 2)))).fun_add
    (((hasDerivAt_const u (1065:ℝ)).fun_mul (hu.fun_pow 4))))).div_const 750 using 1
  · rfl
  unfold g1u
  simp only [id_eq]
  ring

theorem g1_dv (u v : ℝ) : HasDerivAt (fun t => g1 u t) (g1v u v) v := by
  have hu := hasDerivAt_const v u
  have hv := hasDerivAt_id v
  convert ((((((((((hasDerivAt_const v (140:ℝ)).fun_sub
    (((hasDerivAt_const v (103:ℝ)).fun_mul hv))).fun_sub
    (((hasDerivAt_const v (568:ℝ)).fun_mul (hv.fun_pow 2)))).fun_sub
    (((hasDerivAt_const v (142:ℝ)).fun_mul (hv.fun_pow 3)))).fun_add
    (((hasDerivAt_const v (86:ℝ)).fun_mul (hv.fun_pow 4)))).fun_sub
    (((hasDerivAt_const v (157:ℝ)).fun_mul (hu.fun_pow 2)))).fun_sub
    ((((hasDerivAt_const v (366:ℝ)).fun_mul (hu.fun_pow 2)).fun_mul hv))).fun_add
    ((((hasDerivAt_const v (697:ℝ)).fun_mul (hu.fun_pow 2)).fun_mul (hv.fun_pow 2)))).fun_add
    (((hasDerivAt_const v (1065:ℝ)).fun_mul (hu.fun_pow 4))))).div_const 750 using 1
  · rfl
  unfold g1v
  simp only [id_eq]
  ring

theorem g2_du (u v : ℝ) : HasDerivAt (fun t => g2 t v) (g2u u v) u := by
  have hu := hasDerivAt_id u
  have hv := hasDerivAt_const u v
  convert ((((((((hasDerivAt_const u (1339:ℝ)).fun_mul hu).fun_add
    ((((hasDerivAt_const u (275:ℝ)).fun_mul hu).fun_mul hv))).fun_sub
    ((((hasDerivAt_const u (1771:ℝ)).fun_mul hu).fun_mul (hv.fun_pow 2)))).fun_sub
    ((((hasDerivAt_const u (768:ℝ)).fun_mul hu).fun_mul (hv.fun_pow 3)))).fun_sub
    (((hasDerivAt_const u (727:ℝ)).fun_mul (hu.fun_pow 3)))).fun_sub
    ((((hasDerivAt_const u (69:ℝ)).fun_mul (hu.fun_pow 3)).fun_mul hv)))).div_const 750 using 1
  · rfl
  unfold g2u
  simp only [id_eq]
  ring

theorem g2_dv (u v : ℝ) : HasDerivAt (fun t => g2 u t) (g2v u v) v := by
  have hu := hasDerivAt_const v u
  have hv := hasDerivAt_id v
  convert ((((((((hasDerivAt_const v (1339:ℝ)).fun_mul hu).fun_add
    ((((hasDerivAt_const v (275:ℝ)).fun_mul hu).fun_mul hv))).fun_sub
    ((((hasDerivAt_const v (1771:ℝ)).fun_mul hu).fun_mul (hv.fun_pow 2)))).fun_sub
    ((((hasDerivAt_const v (768:ℝ)).fun_mul hu).fun_mul (hv.fun_pow 3)))).fun_sub
    (((hasDerivAt_const v (727:ℝ)).fun_mul (hu.fun_pow 3)))).fun_sub
    ((((hasDerivAt_const v (69:ℝ)).fun_mul (hu.fun_pow 3)).fun_mul hv)))).div_const 750 using 1
  · rfl
  unfold g2v
  simp only [id_eq]
  ring

theorem boundary (v : ℝ) (hv : v^2 = 1) : f2 0 v = 0 := by
  have h4 : v^4 = 1 := by rw [show 4 = 2*2 by rfl, pow_mul,hv,one_pow]
  simp only [f2,hv,h4]
  ring

end RankCompetition.NR01.Flux
