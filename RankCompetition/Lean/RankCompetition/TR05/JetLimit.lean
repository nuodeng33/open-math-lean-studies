module

public import RankCompetition.TR05.JetCancel
public import Mathlib.Analysis.Analytic.Basic

/-!
The inverse sampling transform preserves the first nonvanishing term under analytic changes in the transverse direction.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Asymptotics
variable {q : ℕ} {α : Fin q → ℝ}
variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : X → E} {P : FormalMultilinearSeries ℝ X E}

theorem along (h : HasFPowerSeriesAt F P 0) (x : X) (n : ℕ) :
    Tendsto (fun s : ℝ => (s^n)⁻¹ • (F (s • x) - P.partialSum (n+1) (s • x)))
      (𝓝[≠] 0) (𝓝 0) := by
  have hs : Tendsto (fun s : ℝ => s) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hx : Tendsto (fun s : ℝ => s • x) (𝓝[≠] 0) (𝓝 0) := by
    simpa using hs.smul_const x
  have h₁ := (h.isBigO_sub_partialSum_pow (n+1)).comp_tendsto hx
  simp only [Function.comp_def,zero_add] at h₁
  apply ((isBigO_refl (fun t : ℝ => (t^n)⁻¹) _).smul h₁).trans_tendsto
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have he : Tendsto (fun t : ℝ => ‖t‖ * ‖x‖^(n+1)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using hs.norm.mul_const (‖x‖^(n+1))
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hne : ‖t‖ ^ n ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (show t ≠ 0 from ht))
  rw [norm_smul,norm_inv,norm_pow,norm_pow,norm_norm,norm_smul,mul_pow,
    pow_succ ‖t‖,mul_assoc,← mul_assoc,inv_mul_cancel₀ hne,one_mul]

theorem remainder (h : HasFPowerSeriesAt F P 0) (i : Fin q) (u : Fin q → X) (w : Fin q → ℝ) :
    Tendsto (fun s : ℝ => (s^i.val)⁻¹ •
      ((∑ j, w j • F (s • u j)) -
        ∑ j, w j • P.partialSum (i.val+1) (s • u j))) (𝓝[≠] 0) (𝓝 0) := by
  have hl := tendsto_finsetSum (univ : Finset (Fin q))
    (fun j _ => (along h (u j) i.val).const_smul (w j))
  simp only [smul_zero,sum_const_zero] at hl
  apply hl.congr
  intro s
  rw [← Finset.sum_sub_distrib,Finset.smul_sum]
  apply sum_congr rfl
  intro j _
  rw [← smul_sub,smul_comm (w j)]

theorem stable (h : Function.Injective α) (hf : AnalyticAt ℝ F 0)
    (x y z : X) (i : Fin q) :
    Tendsto (fun s : ℝ => (s^i.val)⁻¹ •
      ((∑ j, weight α i j • F (s • (α j • x + y))) -
        ∑ j, weight α i j • F (s • (α j • x + z)))) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨p,hp⟩ := hf
  have h₁ := remainder hp i (fun j => α j • x + y) (weight α i)
  have h₂ := remainder hp i (fun j => α j • x + z) (weight α i)
  have hh := h₁.sub h₂
  rw [sub_zero] at hh
  apply hh.congr
  intro s
  have e := partial_cancel h i p (s • x) (s • y) (s • z)
  simp only [smul_add,smul_comm s (α _)]
  rw [← smul_sub,e,sub_sub_sub_cancel_right]

end RankCompetition.TR05.Jet
