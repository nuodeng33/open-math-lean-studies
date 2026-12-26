module

public import RankCompetition.NR01.TransferBoundary
public import RankCompetition.NR01.TransferRectangle
public import RankCompetition.NR01.Flux

/-! Integrate the boundary estimate and remove the smoothing loss.
All source families and power means used here are finite. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset Filter MeasureTheory
open scoped Topology

namespace RankCompetition.NR01.Transfer

def constant : ℝ := (√325 - 1)/18

lemma constant_pos : 0 < constant := by
  unfold constant
  have h : 1 < √325 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 325), Real.sqrt_nonneg 325]
  positivity

lemma constant_eq : 18 * constant^2 + 2 * constant = 18 := by
  unfold constant
  linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 325)]

lemma smoothing_choice (n : ℕ) {C : ℝ} (hc : constant < C) :
    ∃ s : Smoothing n, 18 * s.c^2 ≤ 18*C^2+2*C := by
  let d := (18*C^2+2*C)/18
  have hd : 1 < d := by
    unfold d
    linarith only [hc, constant_eq, pow_le_pow_left₀ constant_pos.le hc.le 2]
  have hp : 1 < √d := by
    nlinarith [Real.sq_sqrt (show 0 ≤ d by linarith),Real.sqrt_nonneg d]
  obtain ⟨s,hs⟩ := Smoothing.exists_of_one_lt hp n
  refine ⟨s,?_⟩
  rw [hs,Real.sq_sqrt (by linarith : 0 ≤ d)]
  unfold d
  linarith

namespace Profile

variable {n : ℕ} {a b : Profile n} {C R : ℝ}

lemma regular_ae (a : Profile n) : ∀ᵐ x ∂(volume : Measure ℝ), a.RegularAt x := by
  have h (c : ℝ) : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ c := by
    rw [ae_iff]
    simp
  filter_upwards [ae_all_iff.mpr (fun i => h (left (a.center i))),
    ae_all_iff.mpr (fun i => h (right (a.center i)))] with x hl hr
  by_cases hx : ∃ i, a.Live x i
  · exact Or.inr hx
  left
  intro i hi
  rcases (hl i).lt_or_gt with h₁ | h₁
  · exact Or.inl h₁
  rcases (hr i).lt_or_gt with h₂ | h₂
  · exact (hx ⟨i,hi,h₁,h₂⟩).elim
  exact Or.inr h₂

def interaction (a b : Profile n) := ∑ i ∈ a.idx, a.weightAt b i

lemma interaction_swap (a b : Profile n) : a.interaction b = b.interaction a := by
  unfold interaction weightAt
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [abs_sub_comm,mul_comm (a.ht j)]

lemma merit_integral (ha : a.bounded) (b : Profile n) (C : ℝ) (hr : 2*n+2 ≤ R) :
    IntegrableOn (a.merit b C) (Set.Ioc (-R) R) ∧
    (∫ x in Set.Ioc (-R) R, a.merit b C x) = a.interaction b / 2 - a.idx.card*C := by
  let f (i : Fin n) := (Set.Ioo (left (a.center i)) (right (a.center i))).indicator
    (fun _ => a.weightAt b i / 2 - C)
  have hi (i) (_ : i ∈ a.idx) : IntegrableOn (f i) (Set.Ioc (-R) R) :=
    (integrable_const _).indicator measurableSet_Ioo
  have he (i) : (∫ x in Set.Ioc (-R) R, f i x) = a.weightAt b i / 2 - C := by
    have h : Set.Ioo (left (a.center i)) (right (a.center i)) ⊆ Set.Ioc (-R) R := by
      intro x hx
      obtain ⟨hl,hu⟩ := hx
      obtain ⟨h₁,h₂⟩ := abs_le.mp (ha i)
      unfold left at hl
      unfold right at hu
      constructor <;> linarith
    unfold f
    rw [setIntegral_indicator measurableSet_Ioo,Set.inter_eq_right.mpr h,
      setIntegral_const,Real.volume_real_Ioo_of_le (left_lt_right _).le]
    rw [show right (a.center i) - left (a.center i) = 1 by unfold left right; ring, one_smul]
  refine ⟨integrable_finsetSum a.idx hi, ?_⟩
  change (∫ x in Set.Ioc (-R) R, ∑ i ∈ a.idx, f i x) = _
  rw [integral_finsetSum a.idx hi]
  simp_rw [he]
  rw [sum_sub_distrib,← sum_div,sum_const,nsmul_eq_mul]
  rfl

lemma bottom_integral (ha : a.bounded) (hb : b.bounded) (C : ℝ) (hr : 2*n+2 ≤ R) :
    IntegrableOn (a.bottom b C) (Set.Ioc (-R) R) ∧
    (∫ x in Set.Ioc (-R) R, a.bottom b C x) =
      (36*C+2)*(a.interaction b - (a.idx.card + (b.idx.card:ℝ))*C) := by
  obtain ⟨h₁,e₁⟩ := merit_integral ha b C hr
  obtain ⟨h₂,e₂⟩ := merit_integral hb a C hr
  refine ⟨(Integrable.add h₁ h₂).const_mul _, ?_⟩
  unfold bottom
  rw [integral_const_mul, integral_add h₁ h₂,e₁,e₂,interaction_swap b a]
  ring

lemma smoothed_bound (h : a.admissible b) (ha : a.bounded) (hb : b.bounded)
    (hc : constant < C) :
    a.interaction b ≤ (a.idx.card + (b.idx.card:ℝ))*C := by
  obtain ⟨s,hs⟩ := smoothing_choice n hc
  obtain ⟨K,hK,hd⟩ := decay h ha hb s
  have hp := constant_pos.trans hc
  have hv : PositiveDiv (a.X b s) (a.T b s) :=
    ⟨fun _ ht => regular a b s ht, fun _ ht => nonnegative_divergence Flux.pointwise h s ht⟩
  have ht : LowerTrace (a.T b s) (a.bottom b C) := by
    filter_upwards [a.regular_ae,b.regular_ae] with x hu hw
    exact bottom_at h s hp hs hu hw
  have e := half_plane hv hK hd ht (fun _ hr => bottom_integral ha hb C hr)
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right e (by positivity : 0 < 36*C+2))

theorem integral_bound (h : a.admissible b) (ha : a.bounded) (hb : b.bounded) :
    a.interaction b ≤ (a.idx.card + (b.idx.card:ℝ))*constant := by
  have hc : Tendsto (fun C => (a.idx.card + (b.idx.card:ℝ))*C)
      (𝓝[>] constant) (𝓝 ((a.idx.card + (b.idx.card:ℝ))*constant)) :=
    (continuous_const.mul continuous_id).continuousAt.continuousWithinAt
  apply ge_of_tendsto hc
  filter_upwards [self_mem_nhdsWithin] with C hl
  exact smoothed_bound h ha hb hl

end Profile

end RankCompetition.NR01.Transfer
