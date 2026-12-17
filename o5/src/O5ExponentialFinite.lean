module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic

@[expose] public section

/-! Repeated exponents and exact cancellations are merged before taking the
asymptotic of a finite mode sum. No assumption that naive leading terms survive. -/

open Filter Finset
open scoped Topology
namespace MAIS.O5Exponential
noncomputable section
variable {A E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def modeSum (S : Finset A) (r : A → ℝ) (c : A → E) (t : ℝ) : E :=
  ∑ i ∈ S, Real.exp (r i * t) • c i

theorem modeSum_group (S : Finset A) (r : A → ℝ) (c : A → E) (t : ℝ) :
    modeSum S r c t = modeSum (S.image r) id
      (fun a => ∑ i ∈ S.filter (fun j => r j = a), c i) t := by
  classical
  unfold modeSum
  simp only [id_eq, Finset.smul_sum]
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun i hi => Finset.mem_image_of_mem r hi) (fun i => Real.exp (r i * t) • c i)]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]

theorem modeSum_distinct_lead (S : Finset ℝ) (c : ℝ → E) :
    modeSum S id c = 0 ∨ ∃ a ∈ S, c a ≠ 0 ∧
      Tendsto (fun t => Real.exp (-a * t) • modeSum S id c t) atTop (𝓝 (c a)) := by
  classical
  let V := S.filter (fun i => c i ≠ 0)
  have hS (t : ℝ) : modeSum S id c t = modeSum V id c t := by
    unfold modeSum
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hni
    have hz : c i = 0 := by
      by_contra h
      exact hni (Finset.mem_filter.mpr ⟨hi,h⟩)
    simp [hz]
  by_cases h : V.Nonempty
  · let a := V.max' h
    have ha : a ∈ V := V.max'_mem h
    have hac : c a ≠ 0 := (Finset.mem_filter.mp ha).2
    right
    refine ⟨a,(Finset.mem_filter.mp ha).1,hac,?_⟩
    have ht : Tendsto (fun t : ℝ => ∑ i ∈ V, Real.exp ((i - a) * t) • c i) atTop
        (𝓝 (∑ i ∈ V, if i = a then c a else 0)) := by
      apply tendsto_finsetSum V
      intro i hi
      by_cases he : i = a
      · subst i
        simp
      · have hlt : i < a := lt_of_le_of_ne (V.le_max' _ hi) he
        have hExp : Tendsto (fun t : ℝ => Real.exp ((i - a) * t)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr hlt))
        simpa [he] using hExp.smul (tendsto_const_nhds (x := c i))
    have hterm : (∑ i ∈ V, if i = a then c a else (0:E)) = c a := by simp [ha]
    rw [hterm] at ht
    convert ht using 1
    funext t
    rw [hS, modeSum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [smul_smul, ← Real.exp_add]
    simp only [id_eq]
    congr 2 <;> ring
  · left
    have hV : V = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    funext t
    rw [hS, hV]
    simp [modeSum]

theorem modeSum_leading (S : Finset A) (r : A → ℝ) (c : A → E) :
    modeSum S r c = 0 ∨ ∃ a ∈ S.image r, ∃ w : E, w ≠ 0 ∧
      Tendsto (fun t => Real.exp (-a * t) • modeSum S r c t) atTop (𝓝 w) := by
  classical
  let C (a : ℝ) : E := ∑ i ∈ S.filter (fun j => r j = a), c i
  have hg : modeSum S r c = modeSum (S.image r) id C :=
    funext (modeSum_group S r c)
  rw [hg]
  rcases modeSum_distinct_lead (S.image r) C with h | ⟨a,ha,hc,ht⟩
  · exact Or.inl h
  · exact Or.inr ⟨a,ha,C a,hc,ht⟩

theorem rescale_zero_of_exponent_le {a b : ℝ} (hab : a ≤ b) (v : ℝ → E)
    (hv : Tendsto (fun t => Real.exp (-a * t) • v t) atTop (𝓝 0)) :
    Tendsto (fun t => Real.exp (-b * t) • v t) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.mp hv)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hab) ht))
    (norm_nonneg _)

#print axioms modeSum_leading
#print axioms rescale_zero_of_exponent_le
end
end MAIS.O5Exponential
