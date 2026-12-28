import RadicalPairTangent
import Mathlib.Tactic.Module
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Chain rule to order three and conversion back from the square parameter.
The acceleration is the coefficient of t², with the factor 1/2 included. -/
namespace MF25.RayJet
open Filter Topology Set
noncomputable section
set_option maxHeartbeats 600000

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def acc (Z : ℝ → X) := (2:ℝ)⁻¹ • deriv (deriv Z) 0

def quad (F : X → Y) (x k : X) :=
  (2:ℝ)⁻¹ • fderiv ℝ (fderiv ℝ F) x k k

def aug (F : X → Y) (x k : X) (σ : X →L[ℝ] ℝ) : X →L[ℝ] Y :=
  fderiv ℝ F x + σ.smulRight (quad F x k)

theorem aug_apply (F : X → Y) (x k : X) (σ : X →L[ℝ] ℝ) (v : X) :
    aug F x k σ v = fderiv ℝ F x v + σ v • quad F x k := rfl

variable [CompleteSpace X] [CompleteSpace Y] {F : X → Y} {Z : ℝ → X}

theorem chain_two {t : ℝ} (hz : AnalyticAt ℝ Z t) (hf : AnalyticAt ℝ F (Z t)) :
    deriv (deriv (F ∘ Z)) t =
      fderiv ℝ (fderiv ℝ F) (Z t) (deriv Z t) (deriv Z t) +
      fderiv ℝ F (Z t) (deriv (deriv Z) t) := by
  have eq : deriv (F ∘ Z) =ᶠ[𝓝 t] (fun s => fderiv ℝ F (Z s) (deriv Z s)) := by
    filter_upwards [hz.eventually_analyticAt,
      hz.continuousAt.eventually hf.eventually_analyticAt] with s hs he
    exact (he.differentiableAt.hasFDerivAt.comp_hasDerivAt s hs.differentiableAt.hasDerivAt).deriv
  rw [eq.deriv_eq]
  exact ((hf.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt t
    hz.differentiableAt.hasDerivAt).clm_apply hz.deriv.differentiableAt.hasDerivAt).deriv

theorem chain_three (hz : AnalyticAt ℝ Z 0) (hf : AnalyticAt ℝ F (Z 0)) :
    let k := deriv Z 0
    let a := deriv (deriv Z) 0
    deriv (deriv (deriv (F ∘ Z))) 0 =
      fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (Z 0) k k k +
      (3:ℝ) • fderiv ℝ (fderiv ℝ F) (Z 0) k a +
      fderiv ℝ F (Z 0) (deriv (deriv (deriv Z)) 0) := by
  dsimp only
  have eq : deriv (deriv (F ∘ Z)) =ᶠ[𝓝 (0:ℝ)] (fun s =>
      fderiv ℝ (fderiv ℝ F) (Z s) (deriv Z s) (deriv Z s) +
      fderiv ℝ F (Z s) (deriv (deriv Z) s)) := by
    filter_upwards [hz.eventually_analyticAt,
      hz.continuousAt.eventually hf.eventually_analyticAt] with s hs he
    exact chain_two hs he
  have z := hz.differentiableAt.hasDerivAt
  have z' := hz.deriv.differentiableAt.hasDerivAt
  have z'' := hz.deriv.deriv.differentiableAt.hasDerivAt
  have first := hf.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 z
  have second := hf.fderiv.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 z
  have d := (((second.clm_apply z').clm_apply z').add (first.clm_apply z'')).deriv
  rw [eq.deriv_eq]
  refine d.trans ?_
  have add (h j : X →L[ℝ] Y) (v : X) : (h+j) v = h v + j v := rfl
  simp only [Function.comp_apply,add]
  rw [hf.contDiffAt.isSymmSndFDerivAt_of_omega.eq (deriv (deriv Z) 0) (deriv Z 0)]
  module

omit [CompleteSpace X] in
theorem acc_eq_of_square {x v : X}
    (h : Z =ᶠ[𝓝 (0:ℝ)] fun t => x + t^2 • v) :
    deriv Z 0 = 0 ∧ acc Z = v := by
  have d (s : ℝ) : HasDerivAt (fun t : ℝ => x + t^2 • v) ((2*s) • v) s := by
    simpa using (((hasDerivAt_id' s).pow 2).smul_const v).const_add x
  have e : deriv Z =ᶠ[𝓝 (0:ℝ)] fun s => (2*s) • v :=
    h.eventuallyEq_nhds.mono fun s he => he.deriv_eq.trans (d s).deriv
  refine ⟨by simpa using e.self_of_nhds,?_⟩
  unfold acc
  rw [e.deriv_eq,(((hasDerivAt_id' (0:ℝ)).const_mul 2).smul_const v).deriv]
  simp

theorem dslope_acc (hz : AnalyticAt ℝ Z 0) : deriv (dslope Z 0) 0 = acc Z := by
  let D := dslope Z 0
  have hD := hz.dslope 0
  have iden : Z = (fun s : ℝ => Z 0 + s • D s) := by
    funext s
    have eq : s • D s = Z s - Z 0 := by simpa [D] using sub_smul_dslope Z 0 s
    rw [eq,add_comm,sub_add_cancel]
  have e : deriv Z =ᶠ[𝓝 (0:ℝ)] fun s => s • deriv D s + D s := by
    filter_upwards [hD.eventually_analyticAt] with s hs
    have d := ((hasDerivAt_id' s).smul hs.differentiableAt.hasDerivAt).const_add (Z 0)
    nth_rw 1 [iden]
    simpa only [one_smul] using! d.deriv
  have d := (((hasDerivAt_id' (0:ℝ)).smul hD.deriv.differentiableAt.hasDerivAt).add
    hD.differentiableAt.hasDerivAt).deriv
  unfold acc
  rw [e.deriv_eq]
  rw [show deriv (fun s : ℝ => s • deriv D s + D s) 0 =
    (0:ℝ) • deriv (deriv D) 0 + (1:ℝ) • deriv D 0 + deriv D 0 from d]
  simp only [zero_smul,zero_add,one_smul,← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  rfl

theorem straight_square (hz : AnalyticAt ℝ Z 0) (hd : deriv Z 0 = 0)
    {g : ℝ → X} {x : X} (he : ∀ᶠ t in 𝓝[>] (0:ℝ), g (t^2)-x = Z t-Z 0) :
    Tendsto (fun u : ℝ => u⁻¹ • (g u-x)) (𝓝[>] 0) (𝓝 (acc Z)) := by
  have ht : Tendsto (dslope (dslope Z 0) 0) (𝓝[>] (0:ℝ)) (𝓝 (acc Z)) := by
    have hc := ((hz.dslope 0).dslope 0).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    simpa only [dslope_same,dslope_acc hz] using hc
  apply tendsto_def.mpr
  intro U hU
  apply MF25.NILWitness.sqrt_eventually_right
  filter_upwards [he,ht.eventually hU,self_mem_nhdsWithin] with t e y hp
  have hn : t ≠ 0 := ne_of_gt hp
  change (t^2)⁻¹ • (g (t^2)-x) ∈ U
  rw [e,pow_two,mul_inv, mul_smul]
  simpa only [dslope_of_ne _ hn,slope_def_module,dslope_same,hd,sub_zero] using! y

#print axioms chain_two
#print axioms chain_three
#print axioms acc_eq_of_square
#print axioms straight_square
end
end MF25.RayJet
