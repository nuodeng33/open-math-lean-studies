import WallExact
import Mathlib.Analysis.Real.Sqrt

open PowerSeries
noncomputable section
namespace FourTests

structure Mix where
  x : ℝ
  y : ℝ
  z : ℝ
  w : ℝ
  hx : 0 ≤ x
  hy : 0 ≤ y
  hz : 0 ≤ z
  hw : 0 ≤ w
  unit : x + y + z + w = 3

def Mix.apply (m : Mix) (g : Wall → ℤ) : ℝ :=
  m.x*g .a + m.y*g .b + m.z*g .c + m.w*g .d

theorem Mix.bound (m : Mix) {g f : Wall → ℤ} (hle : ∀ i, g i ≤ f i) :
    m.apply g ≤ m.apply f := by
  exact add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (Int.cast_le.mpr (hle _)) m.hx)
    (mul_le_mul_of_nonneg_left (Int.cast_le.mpr (hle _)) m.hy))
    (mul_le_mul_of_nonneg_left (Int.cast_le.mpr (hle _)) m.hz))
    (mul_le_mul_of_nonneg_left (Int.cast_le.mpr (hle _)) m.hw)

def alpha := Real.sqrt (1/2)

theorem square : 2 * alpha^2 = 1 := by
  unfold alpha
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

theorem nonneg : 0 ≤ alpha := Real.sqrt_nonneg _
theorem atMost : alpha ≤ 1 := by nlinarith [square]

def mix1 : Mix :=
  ⟨0,alpha,0,3-alpha,le_rfl,nonneg,le_rfl,by linarith [atMost],by ring⟩
def mix2 : Mix :=
  ⟨1,alpha,alpha,2-2*alpha,by norm_num,nonneg,nonneg,by linarith [atMost],by ring⟩

theorem pair_real (e : ℕ) (h : Wall) (u v : ℤ) :
    mix1.apply (target e h u v) ≤ 255*e ∨ mix2.apply (target e h u v) ≤ 255*e := by
  by_contra! he
  have h1 := he.1
  have h2 := he.2
  cases h <;> simp only [Mix.apply, mix1, mix2, target, payoff, ax, ay] at h1 h2 <;>
    push_cast at h1 h2
  · linarith only [h1]
  · linarith only [h1,h2]
  · linarith only [h2]
  · have hlt : 0 < alpha := by nlinarith [nonneg, square]
    have hg := mul_lt_mul_of_pos_left h2 hlt
    have hf := mul_le_mul_of_nonneg_left h1.le (sub_nonneg.mpr atMost)
    linarith only [hf, hg, congrArg (fun z : ℝ => z*v) square]

theorem series_real (e : ℕ) {t : PS} (ht : t.order = ↑e)
    (a : Arc) (g : Wall → ℕ) (hg : a.valid t g) :
    mix1.apply (fun i => g i) ≤ 255*e ∨ mix2.apply (fun i => g i) ≤ 255*e := by
  obtain ⟨h,u,v,_,hq⟩ := compress ht hg
  exact (pair_real e h u v).imp ((mix1.bound hq).trans) ((mix2.bound hq).trans)

end FourTests
