module

public import ConeNull
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Data.Finset.Max

@[expose] public section

/-! A finite-dimensional cone in eigenvector coordinates with the sup norm.
The cone contains any difference whose norm is attained in a coordinate
with |λ|>1. This includes repeated and negative unstable eigenvalues. -/
noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology NNReal
namespace MAIS.Cone
variable {ι : Type*} [Fintype ι]

def fast (d x : ι → ℝ) : Prop := ∃ i, 1 < ‖d i‖ ∧ ‖x i‖ = ‖x‖

theorem gap {d : ι → ℝ} {i : ι} (h : 1 < ‖d i‖) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ k, 1 < ‖d k‖ → 1 + 3 * ε ≤ ‖d k‖ := by
  classical
  let s := Finset.univ.filter fun k => 1 < ‖d k‖
  obtain ⟨k,hk,hmin⟩ := Finset.exists_min_image s (fun j => ‖d j‖)
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  have h₁ := (Finset.mem_filter.mp hk).2
  refine ⟨(‖d k‖ - 1) / 3, by linarith only [h₁], fun j hj => ?_⟩
  linarith only [hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)]

theorem norm_attained (i : ι) (x : ι → ℝ) : ∃ j, ‖x j‖ = ‖x‖ := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun k => ‖x k‖)
    ⟨i,Finset.mem_univ _⟩
  exact ⟨j,le_antisymm (norm_le_pi_norm x j)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg (x j))).mpr fun k => hj k (Finset.mem_univ _))⟩

theorem advance {d x y : ι → ℝ} {ε : ℝ} (he : 0 < ε)
    (hg : ∀ k, 1 < ‖d k‖ → 1 + 3 * ε ≤ ‖d k‖)
    (h : fast d x) (hx : 0 < ‖x‖)
    (ha : ∀ i, ‖y i - d i * x i‖ ≤ ε * ‖x‖) :
    fast d y ∧ (1 + 2 * ε) * ‖x‖ ≤ ‖y‖ := by
  obtain ⟨i,hi,hix⟩ := h
  have h₁ := (norm_sub_norm_le (d i * x i) (y i)).trans
    ((norm_sub_rev (d i * x i) (y i)).le.trans (ha i))
  rw [norm_mul,hix] at h₁
  have hy : (1 + 2 * ε) * ‖x‖ ≤ ‖y‖ :=
    by linarith only [h₁, mul_le_mul_of_nonneg_right (hg i hi) hx.le, norm_le_pi_norm y i]
  obtain ⟨j,hj⟩ := norm_attained i y
  refine ⟨⟨j, ?_, hj⟩,hy⟩
  have h₂ := (norm_sub_norm_le (y j) (d j * x j)).trans (ha j)
  rw [norm_mul,hj] at h₂
  by_contra! hbad
  have hsmall := mul_le_mul hbad (norm_le_pi_norm x j) (norm_nonneg _) zero_le_one
  linarith only [h₂, hy, hsmall, mul_pos he hx]

theorem escape {d : ι → ℝ} {X : ℕ → ι → ℝ} {ε : ℝ} (he : 0 < ε)
    (hg : ∀ k, 1 < ‖d k‖ → 1 + 3 * ε ≤ ‖d k‖)
    (hx : 0 < ‖X 0‖) (hf : fast d (X 0))
    (ha : ∀ n i, ‖X (n+1) i - d i * X n i‖ ≤ ε * ‖X n‖)
    (hb : ∀ n, ‖X n‖ ≤ 2) : False := by
  have hy : 1 < 1 + 2 * ε := by linarith
  have growth (n : ℕ) : fast d (X n) ∧ (1 + 2 * ε)^n * ‖X 0‖ ≤ ‖X n‖ := by
    induction n with
    | zero => exact ⟨hf, by simp⟩
    | succ n ih =>
      obtain ⟨hs,hd⟩ := advance he hg ih.1 ((by positivity :
        0 < (1 + 2 * ε)^n * ‖X 0‖).trans_le ih.2) (ha n)
      refine ⟨hs,?_⟩
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih.2 (by positivity)).trans hd
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 / ‖X 0‖) hy
  exact ((div_lt_iff₀ hx).mp hn).not_ge ((growth n).2.trans (hb n))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : E → E} {A : E →L[ℝ] E} {z : E} {d : ι → ℝ}
variable {C : E ≃L[ℝ] (ι → ℝ)}

theorem approx_coords (hf : HasStrictFDerivAt F A z)
    (hd : ∀ v i, C (A v) i = d i * C v i) {ε : ℝ} (he : 0 < ε) :
    ∃ U ∈ 𝓝 z, ∀ a ∈ U, ∀ b ∈ U, ∀ k,
      ‖C (F a - F b) k - d k * C (a - b) k‖ ≤ ε * ‖C (a - b)‖ := by
  have hf' : HasStrictFDerivAt F A (C.symm (C z)) := by simpa using hf
  have hc := C.toContinuousLinearMap.hasStrictFDerivAt.comp (C z)
    (hf'.comp (C z) C.symm.toContinuousLinearMap.hasStrictFDerivAt)
  obtain ⟨W,hw,ha⟩ := hc.approximates_deriv_on_nhds (c := ⟨ε,he.le⟩) (Or.inr he)
  refine ⟨C ⁻¹' W, C.continuous.continuousAt hw, ?_⟩
  intro a ha' b hb' k
  have h := ha (C a) ha' (C b) hb'
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    map_sub, ContinuousLinearEquiv.symm_apply_apply] at h
  rw [← hd (a-b) k, map_sub, map_sub, map_sub, map_sub]
  exact (norm_le_pi_norm _ k).trans h

def trapped (F : E → E) (U : Set E) : Set E := {x | ∀ n : ℕ, F^[n] x ∈ U}

theorem no_fast_pairs (hf : HasStrictFDerivAt F A z)
    (hd : ∀ v i, C (A v) i = d i * C v i) {i : ι} (hi : 1 < ‖d i‖) :
    ∃ U ∈ 𝓝 z, U ⊆ closedBall z 1 ∧
      ∀ a ∈ trapped F U, ∀ b ∈ trapped F U, a ≠ b → ¬fast d (C (a-b)) := by
  obtain ⟨ε,he,hg⟩ := gap hi
  obtain ⟨W,hw,ha⟩ := approx_coords hf hd he
  let U := W ∩ closedBall z 1 ∩ C ⁻¹' closedBall (C z) 1
  have hu : U ∈ 𝓝 z := inter_mem (inter_mem hw (closedBall_mem_nhds _ zero_lt_one))
    (C.continuous.continuousAt (closedBall_mem_nhds _ zero_lt_one))
  refine ⟨U, hu, fun a h => h.1.2, ?_⟩
  intro a hA b hB hab hfast
  let X (n : ℕ) := C (F^[n] a - F^[n] b)
  have h₀ : 0 < ‖X 0‖ := norm_pos_iff.mpr
    (C.map_ne_zero_iff.mpr (sub_ne_zero.mpr hab))
  refine escape (X := X) he hg h₀ hfast ?_ ?_
  · intro n k
    unfold X
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ha _ (hA n).1.1 _ (hB n).1.1 k
  · intro n
    unfold X
    rw [map_sub, ← dist_eq_norm]
    have h₁ : dist (C (F^[n] a)) (C z) ≤ 1 := (hA n).2
    have h₂ : dist (C (F^[n] b)) (C z) ≤ 1 := (hB n).2
    linarith only [h₁,h₂,dist_triangle_right (C (F^[n] a)) (C (F^[n] b)) (C z)]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable (μ : Measure E) [Measure.IsAddHaarMeasure μ]

/-- A real-diagonalizable strict derivative with an eigenvalue of modulus
greater than one implies a null local forward trapped set. -/
theorem diagonal_trap_null (hf : HasStrictFDerivAt F A z)
    (hd : ∀ v i, C (A v) i = d i * C v i) {i : ι} (hi : 1 < ‖d i‖) :
    ∃ U ∈ 𝓝 z, μ (trapped F U) = 0 := by
  classical
  obtain ⟨U,hU,hb,h⟩ := no_fast_pairs hf hd hi
  let R : Set E := {0} ∪ ⋃ j : {j : ι // j ≠ i}, {v | ‖C v j‖ = ‖C v‖}
  have hc : IsClosed R := isClosed_singleton.union (isClosed_iUnion_of_finite fun j =>
    isClosed_eq ((continuous_apply j.val).comp C.continuous).norm C.continuous.norm)
  have hv (t : ℝ) (ht : t ≠ 0) : t • C.symm (Pi.single i 1) ∉ R := by
    let v := t • C.symm (Pi.single i 1)
    have he : C v = t • (Pi.single i 1 : ι → ℝ) := by simp [v]
    have h0 : C v i ≠ 0 := by simp [he,ht]
    have hn : v ≠ 0 := by intro h; exact h0 (by rw [h,map_zero]; rfl)
    rintro (hz | hm)
    · exact hn hz
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hm
      change ‖C v j‖ = ‖C v‖ at hj
      have hx : C v j = 0 := by simp [he,Pi.single_eq_of_ne j.property]
      have hy : 0 < ‖C v‖ := (norm_pos_iff.mpr h0).trans_le (norm_le_pi_norm _ _)
      rw [hx,norm_zero] at hj
      exact hy.ne hj
  refine ⟨U,hU,null_of_closed_forbidden μ (S := trapped F U)
    (fun a ha => hb (ha 0)) hc ?_ _ hv⟩
  intro a ha b hb'
  by_cases he : a = b
  · exact Or.inl (show a-b ∈ ({0} : Set E) by simp [he])
  obtain ⟨j,hj⟩ := norm_attained i (C (a-b))
  have hne : j ≠ i := by
    rintro rfl
    exact h a ha b hb' he ⟨j,hi,hj⟩
  exact Or.inr (mem_iUnion.mpr ⟨⟨j,hne⟩,hj⟩)

#print axioms diagonal_trap_null
end MAIS.Cone
