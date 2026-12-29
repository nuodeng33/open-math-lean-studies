import KumSupport

namespace KumData.Orbit
open Finset
noncomputable section
variable {a b c d : ℝ}

def Realized (a b c d : ℝ) : Prop :=
  ∃ (μ v : Lab → ℝ) (p : Lab → Pt → ℝ), UnitSpin a b c d μ v p ∧
   (∀ l, 0 ≤ μ l) ∧ (∀ l, v l ^ 2 + (∑ i, p l i ^ 2) ≤ 1)

theorem individual (l : Lab) (v : ℝ) (q : Pt → ℝ)
    (hq : v^2 + (∑ i, q i ^ 2) ≤ 1) :
    (v * (5*a/3) + ∑ i, q i * dual l b c d i) * 2 ≤ 1 + radius a b c d := by
  have hs : ∑ i, q i * dual l b c d i * 2 ≤ ∑ i, (q i ^ 2 + dual l b c d i ^ 2) :=
    sum_le_sum fun i _ => by nlinarith [sq_nonneg (q i - dual l b c d i)]
  rw [← sum_mul,sum_add_distrib] at hs
  rw [← length l]
  nlinarith [sq_nonneg (v-5*a/3)]

theorem sharp : Realized a b c d ↔ radius a b c d ≤ 1 := by
  constructor
  · rintro ⟨μ,v,p,h,hm,hv⟩
    have hb : score a b c d μ v p * 2 ≤ (∑ l, μ l) * (1 + radius a b c d) := by
      unfold score
      rw [sum_mul,sum_mul]
      refine sum_le_sum fun l _ => ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (individual l (v l) (p l) (hv l)) (hm l)
    rw [exactScore h,h.1] at hb
    linarith
  · intro h
    refine ⟨_,_,_,plan a b c d,fun l => ?_,fun l => ?_⟩
    · norm_num
    · rw [length]
      exact h

theorem commonScale (x : ℝ) : Realized x x x x ↔ 9275*x^2 ≤ 18 := by
  rw [sharp]
  unfold radius
  constructor <;> intro h <;> linarith

theorem yes23 : Realized (1/23) (1/23) (1/23) (1/23) := by
  rw [commonScale]; norm_num

theorem no22 : ¬ Realized (1/22) (1/22) (1/22) (1/22) := by
  rw [commonScale]; norm_num

theorem noUnit : ¬ Realized 1 1 1 1 := by
  rw [commonScale]; norm_num

end
end KumData.Orbit
