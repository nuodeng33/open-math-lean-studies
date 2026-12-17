module

public import O5QuadraticAnalytic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-! Exact inverse-time equation of the physical squared-activation flow
on 0<s<1, and the right-limit transport for a rescaled parameter profile. -/
open MAIS.SelectionRadial Filter Set
open scoped Topology
namespace MAIS.O5Regular
noncomputable section
variable {G I : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]

def quadraticInverseTime (a s : ℝ) : ℝ := -Real.log s/a

def quadraticInverseParams (a : ℝ) (p : ℝ → Params I G) (s : ℝ) : Params I G :=
  s⁻¹ • p (quadraticInverseTime a s)

omit [Group G] [DecidableEq G] [DecidableEq I] in
theorem quadraticInverseTime_pos {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (hs' : s < 1) :
    0 < quadraticInverseTime a s :=
  div_pos (neg_pos.mpr (Real.log_neg hs hs')) ha

omit [Group G] [DecidableEq G] [DecidableEq I] in
theorem quadraticInverseTime_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (quadraticInverseTime a) (𝓝[>] 0) atTop := by
  have h := ((tendsto_const_mul_atTop_of_neg (neg_lt_zero.mpr (inv_pos.mpr ha))).2
    Real.tendsto_log_nhdsGT_zero)
  exact h.congr (fun s => by unfold quadraticInverseTime; ring)

omit [Group G] [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] in
theorem quadraticInverseParams_limit {a : ℝ} (ha : 0 < a)
    {p : ℝ → Params I G} {Z : Params I G}
    (hZ : Tendsto (fun t => Real.exp (a*t) • p t) atTop (𝓝 Z)) :
    Tendsto (quadraticInverseParams a p) (𝓝[>] 0) (𝓝 Z) := by
  refine (hZ.comp (quadraticInverseTime_tendsto ha)).congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with s hs
  change 0 < s at hs
  change Real.exp (a*quadraticInverseTime a s) • p (quadraticInverseTime a s) =
    s⁻¹ • p (quadraticInverseTime a s)
  have he : a*quadraticInverseTime a s = -Real.log s := by
    unfold quadraticInverseTime
    field_simp
  rw [he,Real.exp_neg,Real.exp_log hs]

theorem hasDerivAt_quadraticInverseParams {rate : ℝ} (hr : 0 < rate)
    {p : ℝ → Params I G} (hp : QuadraticPath rate p) {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    HasDerivAt (quadraticInverseParams (2*rate) p)
      ((2*rate*s^2)⁻¹ • quadraticR (s • quadraticInverseParams (2*rate) p s)) s := by
  let a := 2*rate
  let t := quadraticInverseTime a s
  have ha : 0 < a := by dsimp [a]; positivity
  have ht : 0 < t := quadraticInverseTime_pos ha hs hs'
  have hT : HasDerivAt (quadraticInverseTime a) (-s⁻¹/a) s :=
    (Real.hasDerivAt_log hs.ne').neg.div_const a
  have hp' : HasDerivAt p (-(a • p (quadraticInverseTime a s) +
      quadraticR (p (quadraticInverseTime a s)))) (quadraticInverseTime a s) :=
    quadratic_path_deriv hp ht
  have hP := hp'.scomp s hT
  have hS := (hasDerivAt_inv hs.ne').smul hP
  have hId : s • quadraticInverseParams a p s = p t := by
    change s • (s⁻¹ • p t) = p t
    rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
  rw [hId]
  convert hS using 1
  all_goals first
    | exact funext (fun _ => rfl)
    | change (a*s^2)⁻¹ • quadraticR (p t) =
        s⁻¹ • ((-s⁻¹/a) • (-(a • p t + quadraticR (p t)))) + (-(s^2)⁻¹) • p t
      have h₁ : s⁻¹*(-s⁻¹/a) = -(a*s^2)⁻¹ := by field_simp
      have h₂ : (a*s^2)⁻¹*a = (s^2)⁻¹ := by field_simp
      rw [smul_smul,h₁,neg_smul,smul_neg,neg_neg,smul_add,smul_smul,h₂]
      simp only [neg_smul]
      abel

end
end MAIS.O5Regular
#print axioms MAIS.O5Regular.hasDerivAt_quadraticInverseParams
