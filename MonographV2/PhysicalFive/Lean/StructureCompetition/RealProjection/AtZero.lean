module

public import StructureCompetition.RealProjection.Coordinates
public import Mathlib.Analysis.Polynomial.CauchyBound

/-! A nonzero polynomial has a power lower bound near zero on the right. -/
@[expose] public section
namespace StructureCompetition.RealProjection
open Polynomial Set Filter Topology
open scoped Polynomial
noncomputable section

open scoped NNReal

theorem real_polynomial {f : ℝ → ℝ} (hf : IsPoly f) : ∃ p : ℝ[X], ∀ x, f x = p.eval x := by
  induction hf with
  | const c => exact ⟨C c,by simp⟩
  | linear l => exact ⟨X*C (l 1),fun x => by rw [IsPoly.scalar l,eval_mul,eval_X,eval_C]⟩
  | add _ _ ha hb =>
    obtain ⟨p,hp⟩ := ha
    obtain ⟨q,hq⟩ := hb
    exact ⟨p+q,fun x => by simp only [hp,hq,eval_add]⟩
  | mul _ _ ha hb =>
    obtain ⟨p,hp⟩ := ha
    obtain ⟨q,hq⟩ := hb
    exact ⟨p*q,fun x => by simp only [hp,hq,eval_mul]⟩

lemma point_continuous (f : PolyRing ℝ) : Continuous (fun x => point x f) := by
  obtain ⟨p,hp⟩ := real_polynomial (f := f.val) f.property
  change Continuous f.val
  rw [funext hp]
  exact p.differentiable.continuous

theorem lower_at_zero {f : PolyRing ℝ} (hf : f ≠ 0) :
    ∃ (n : ℕ) (c : ℝ), 0 < c ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, c*ε^n ≤ |point ε f| := by
  obtain ⟨p,hp⟩ := real_polynomial (f := f.val) f.property
  have hn : p ≠ 0 := by
    intro h
    apply hf
    apply Subtype.ext
    funext t
    exact (hp t).trans (by rw [h,eval_zero]; rfl)
  obtain ⟨q,he,hq⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hn 0
  rw [dvd_iff_isRoot,IsRoot.def] at hq
  have hpos := abs_pos.mpr hq
  refine ⟨p.rootMultiplicity 0,|q.eval 0|/2,by positivity,?_⟩
  have h : ∀ᶠ t in 𝓝 (0:ℝ), |q.eval 0|/2 < |q.eval t| :=
    q.differentiable.continuous.abs.continuousAt.eventually (lt_mem_nhds (by linarith))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds h,self_mem_nhdsWithin] with t ht ht'
  change 0 < t at ht'
  change _ ≤ |f.val t|
  rw [hp]
  conv_rhs => rw [he,eval_mul,eval_pow,eval_sub,eval_C,eval_X,sub_zero,abs_mul,
    abs_of_pos (pow_pos ht' _),mul_comm]
  exact mul_le_mul_of_nonneg_right ht.le (by positivity)

lemma small_positive : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε ≤ 1 :=
  (show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).and
    (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds zero_lt_one))

end

end StructureCompetition.RealProjection
