module

public import MAISPairTent

@[expose] public section

/-! Theorem 8 local step. A quantitative comparison to the reflected midpoint
replaces the smoothness argument for a full multivariable neighborhood. -/
open Set MeasureTheory
open scoped Interval
namespace MAIS.AlignmentFrontier.Tied.Pair
noncomputable section

structure Block where
  w : ℝ
  r : ℝ
  b : ℝ
  c : ℝ

namespace Block
variable (p : Block)

def M := (p.w^2 + p.r^2)/2
def u := (p.w^2 - p.r^2)/2
def B := (p.b+p.c)/2
def v := (p.b-p.c)/2
def g := p.w*p.r
def D := |p.u| + |p.v|
def E := p.u^2 + p.v^2
def gap (x y : ℝ) :=
  cost x (p.w^2*x - p.g*y + p.b) + cost x (p.r^2*x-p.g*y+p.c) -
    2 * cost x (p.M*(x-y)+p.B)

structure Good : Prop where
  w : 3/4 ≤ p.w
  r : 3/4 ≤ p.r
  b : -1/16384 ≤ p.b
  c : -1/16384 ≤ p.c

theorem D_nonneg : 0 ≤ p.D := add_nonneg (abs_nonneg _) (abs_nonneg _)
theorem E_nonneg : 0 ≤ p.E := add_nonneg (sq_nonneg _) (sq_nonneg _)
theorem D_bound : p.D^2 ≤ 2 * p.E := by
  unfold D E
  nlinarith only [sq_nonneg (|p.u|-|p.v|),sq_abs p.u,sq_abs p.v]

theorem w_bound {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : |p.u*x+p.v| ≤ p.D := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg hx.1]
  exact add_le_add_left (mul_le_of_le_one_right (abs_nonneg p.u) hx.2) _

theorem gap_cont : Continuous (Function.uncurry p.gap) := by
  unfold Function.uncurry gap cost relu
  fun_prop

theorem g_le_M : p.g ≤ p.M := by
  unfold g M
  nlinarith only [sq_nonneg (p.w-p.r)]

variable {p : Block}

theorem Good.glo (h : p.Good) : 1/2 ≤ p.g := by
  unfold g
  nlinarith [h.w,h.r]

theorem Good.mlo (h : p.Good) : 1/2 ≤ p.M := h.glo.trans p.g_le_M

theorem Good.shift_le (h : p.Good) : p.M-p.g ≤ p.E := by
  have he : p.u^2 = (p.M+p.g)*(p.M-p.g) := by unfold M g u; ring
  have h₁ := mul_le_mul_of_nonneg_right (show 1 ≤ p.M+p.g by linarith [h.mlo,h.glo])
    (sub_nonneg.mpr p.g_le_M)
  unfold E
  nlinarith only [h₁,he,sq_nonneg p.v]

theorem gap_lb (p : Block) {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : 0 ≤ y) :
    -2*x*tent (p.M*x + p.B - p.g*y) p.D - 4*x*((p.M-p.g)*y) ≤ p.gap x y := by
  have h₁ := midpoint x (p.M*x+p.B-p.g*y) (p.u*x+p.v) p.D hx.1 (p.w_bound hx)
  have h₂ := shift x (p.M*(x-y)+p.B) ((p.M-p.g)*y) hx.1
    (mul_nonneg (sub_nonneg.mpr p.g_le_M) hy)
  rw [show p.M*x+p.B-p.g*y+(p.u*x+p.v) = p.w^2*x-p.g*y+p.b by unfold M B u v; ring,
      show p.M*x+p.B-p.g*y-(p.u*x+p.v) = p.r^2*x-p.g*y+p.c by unfold M B u v; ring] at h₁
  rw [show p.M*(x-y)+p.B+(p.M-p.g)*y=p.M*x+p.B-p.g*y by ring] at h₂
  unfold gap
  linarith only [h₁,h₂]

theorem zero_gap (p : Block) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ p.gap 0 y := by
  simpa only [mul_zero,zero_mul,sub_zero] using
    gap_lb p (left_mem_Icc.mpr zero_le_one) hy

theorem Good.positive {x : ℝ} (h : p.Good) (hx : 1/4096 ≤ x) :
    p.gap x 0 = 2*(p.u*x+p.v)^2 := by
  have hx' : 0 ≤ x := by linarith
  have h₁ : 0 ≤ p.w^2*x+p.b := by
    linarith [h.b,mul_le_mul_of_nonneg_right (show (1:ℝ)/2 ≤ p.w^2 by nlinarith [h.w]) hx']
  have h₂ : 0 ≤ p.r^2*x+p.c := by
    linarith [h.c,mul_le_mul_of_nonneg_right (show (1:ℝ)/2 ≤ p.r^2 by nlinarith [h.r]) hx']
  have h₃ : 0 ≤ p.M*x+p.B := by
    unfold M B
    linarith
  simp only [gap,cost,relu,mul_zero,sub_zero,max_eq_right h₁,max_eq_right h₂,max_eq_right h₃]
  unfold M B u v
  ring

theorem Good.first_half (h : p.Good) :
    -(p.E/512) ≤ ∫ x in (0:ℝ)..1/2, p.gap x 0 := by
  have hi := int_tent p.D_nonneg (Or.inl h.mlo) p.B (1/2)
  calc
    _ ≤ ∫ x in (0:ℝ)..1/2, (-2/4096)*tent (p.M*x+p.B) p.D := by
      rw [intervalIntegral.integral_const_mul]
      linarith only [hi,p.D_bound]
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        (by apply Continuous.intervalIntegrable; unfold tent relu; fun_prop)
        (by apply Continuous.intervalIntegrable; unfold gap cost relu; fun_prop)
      intro x hx
      have hn := tent_nonneg p.D_nonneg (p.M*x+p.B)
      rcases le_total (1/4096) x with hx'|hx'
      · rw [h.positive hx']
        nlinarith only [hn,sq_nonneg (p.u*x+p.v)]
      · have hg := gap_lb p (show x ∈ Icc (0:ℝ) 1 from ⟨hx.1,by linarith [hx.2]⟩)
          (le_refl (0:ℝ))
        simp only [mul_zero,sub_zero] at hg
        linarith only [hg,mul_le_mul_of_nonneg_right hx' hn]

theorem Good.axis (h : p.Good) :
    p.E/256 ≤ ∫ x in (0:ℝ)..1, p.gap x 0 := by
  have hf : Continuous (fun x => p.gap x 0) := by unfold gap cost relu; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 (1/2)) (hf.intervalIntegrable (1/2) 1)]
  have ha : (∫ x in (1/2:ℝ)..1, p.gap x 0) = 2 * ∫ x in (1/2:ℝ)..1, (p.u*x+p.v)^2 := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (1:ℝ)/2 ≤ 1)] at hx
    exact h.positive (by linarith [hx.1])
  have ht : p.E/256 ≤ ∫ x in (1/2:ℝ)..1, (p.u*x+p.v)^2 := tail_bound _ _
  rw [ha]
  linarith only [ht,h.first_half,p.E_nonneg]

theorem Good.slice (h : p.Good) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    -12*p.E ≤ ∫ y in (0:ℝ)..1, p.gap x y := by
  have hg' : -p.g ≤ -1/2 := by linarith [h.glo]
  have hi := int_tent p.D_nonneg (Or.inr hg') (p.M*x+p.B) 1
  calc
    _ ≤ ∫ y in (0:ℝ)..1, -2 * tent (-p.g*y+(p.M*x+p.B)) p.D - 4*p.E := by
      rw [intervalIntegral.integral_sub
        (by apply Continuous.intervalIntegrable; unfold tent relu; fun_prop) intervalIntegrable_const,
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const,sub_zero,one_smul]
      linarith only [hi,p.D_bound]
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on zero_le_one
        (by apply Continuous.intervalIntegrable; unfold tent relu; fun_prop)
        (by apply Continuous.intervalIntegrable; unfold gap cost relu; fun_prop)
      intro y hy
      rw [show -p.g*y+(p.M*x+p.B)=p.M*x+p.B-p.g*y by ring]
      have hn := tent_nonneg p.D_nonneg (p.M*x+p.B-p.g*y)
      have hshift := (mul_le_of_le_one_left (mul_nonneg (sub_nonneg.mpr p.g_le_M) hy.1)
        hx.2).trans ((mul_le_of_le_one_right (sub_nonneg.mpr p.g_le_M) hy.2).trans h.shift_le)
      linarith only [gap_lb p hx hy.1,mul_le_of_le_one_left hn hx.2,hshift]

theorem Good.square (h : p.Good) :
    -12*p.E ≤ ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, p.gap x y := by
  have hc : Continuous (fun x => ∫ y in (0:ℝ)..1, p.gap x y) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    exact continuous_parametric_integral_of_continuous (μ := volume) p.gap_cont isCompact_Icc
  simpa using (intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_const (c := -12*p.E)) (hc.intervalIntegrable (μ := volume) 0 1)
    (fun x hx => h.slice hx))

theorem Good.expectation (h : p.Good) {s : ℝ} (hs : 1/2 < s) (hs' : s < 1) :
    ((s*(1-s))/256 - 12*(1-s)^2)*p.E ≤ pairExpectation s p.gap := by
  have h₀ : 0 < s := by linarith
  have hq := sub_pos.mpr hs'
  have h₁ : 0 ≤ ∫ y in (0:ℝ)..1, p.gap 0 y :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ hy => zero_gap _ hy.1)
  have h₂ := mul_nonneg (sq_nonneg s) (zero_gap p (le_refl 0))
  have h₃ := mul_le_mul_of_nonneg_left (h.axis.trans (le_add_of_nonneg_right h₁))
    (mul_nonneg h₀.le hq.le)
  have h₄ := mul_le_mul_of_nonneg_left h.square (sq_nonneg (1-s))
  unfold pairExpectation
  linarith only [h₂,h₃,h₄]

#print axioms Good.expectation

end Block
end
end MAIS.AlignmentFrontier.Tied.Pair
