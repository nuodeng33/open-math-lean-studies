import ScaleReturnUniversal

namespace ScaleReturn

open MeasureTheory Set
open scoped Classical

structure Level (m : ℕ) (R : ℝ) (W : Type*) (cost : W → ℕ) (ok : W → Prop) where
  base : ℝ
  bound : ℝ
  exponent : ℕ
  hbase : 2 ≤ base
  hbound : bound ≤ base
  hR : radius base exponent (m+1) ≤ R
  channels : Type
  finite : Fintype channels
  frames : Type
  measurable : MeasurableSpace frames
  law : @Measure frames measurable
  probability : @IsProbabilityMeasure frames measurable law
  number : frames → channels → ℕ → ℕ
  exceptions : Fin (m+2) → Set frames
  increasing : ∀ x i, Monotone (number x i)
  integrable : Integrable (fun x => ((∑ i, number x i (m+1) : ℕ) : ℝ)) law
  average : (∫ x, ((∑ i, number x i (m+1) : ℕ) : ℝ) ∂law) ≤ (m : ℝ) + 1/2
  exceptional : ∀ i, law.real (exceptions i) < 1 / (2 * (m + 1 : ℝ) * (m + 2))
  repair : ∀ x, (∀ i, x ∉ exceptions i) → ∀ j ≤ m,
    (∀ i, number x i j = number x i (j+1)) → (∑ i, number x i j) ≤ m →
    base ≤ radius base exponent j → 2 * radius base exponent j ≤ radius base exponent (j+1) →
    radius base exponent (j+1) ≤ R →
    bound / radius base exponent (j+1) ≤ 1 / radius base exponent j ^ exponent →
      ∃ w, ok w ∧ cost w = ∑ i, number x i j

theorem get_witness {m : ℕ} {R : ℝ} {W : Type*} {cost : W → ℕ} {ok : W → Prop}
    (P : Level m R W cost ok) : ∃ w, ok w ∧ cost w ≤ m := by
  let _ := P.finite
  let _ := P.measurable
  let _ := P.probability
  exact recover P.hbase P.hbound P.hR P.number P.exceptions P.increasing
    P.integrable P.average P.exceptional cost ok P.repair

end ScaleReturn
