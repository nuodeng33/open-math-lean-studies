import ParityPacking

/-! Use the complete four-variable volume, keeping the initial readout as
    a coordinate. This removes slicing and all conditional measures. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Packing
open MeasureTheory Measure Set Metric Module
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

def radix (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : Type*) [Fintype I] : ℕ := 2 * (Fintype.card I * 2^finrank ℝ E)

theorem word_bound {I : Type*} [Fintype I] [Nonempty I] {S : Set E} (n : ℕ)
    (code : E → (Fin n → I)) (F : E → E) (b : ℝ≥0∞)
    (hl : ∀ x ∈ S, ∀ y ∈ S, code x = code y → dist x y ≤ (2:ℝ)^n * dist (F x) (F y))
    (hb : (radix E I:ℝ≥0∞)^n * haus E (F '' S) ≤ b) :
    (2:ℝ≥0∞)^n * haus E S ≤ b := by
  let T (w : Fin n → I) := {x | x ∈ S ∧ code x = w}
  have hx : S ⊆ ⋃ w, T w := fun x h => mem_iUnion.mpr ⟨code x,h,rfl⟩
  have hi (w : Fin n → I) :
      haus E (T w) ≤ ((2:ℝ≥0∞)^n)^finrank ℝ E * haus E (F '' S) := by
    have h := inverse_bound (F:=F) (n:=n) (X:=T w) (by
      intro x hx y hy
      exact hl x hx.1 y hy.1 (hx.2.trans hy.2.symm))
    exact h.trans (mul_le_mul_left' (measure_mono (image_mono (show T w ⊆ S from fun _ h => h.1))) _)
  have hh := ((measure_mono (μ:=haus E) hx).trans (measure_iUnion_le T))
  rw [tsum_fintype] at hh
  have h := hh.trans (Finset.sum_le_sum (fun w _ => hi w))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow] at h
  apply (mul_le_mul_left' h ((2:ℝ≥0∞)^n)).trans
  apply le_trans _ hb
  simp only [radix,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,mul_pow]
  rw [←pow_mul, Nat.mul_comm n (finrank ℝ E),pow_mul]
  exact le_of_eq (by ring)

theorem null [SecondCountableTopology E] {I : Type*} [Fintype I] [Nonempty I] {S : Set E}
    (f : E → ℝ) (hc : Continuous f) (v : E) (d : ℝ)
    (hv : ∀ x : E, ∀ t : ℝ, f (t • v + x) = t*d + f x)
    (R C : ℝ) (hd : 2*C < d) (hp : 0 < d)
    (code : ∀ n : ℕ, E → (Fin n → I)) (F : ℕ → E → E)
    (hl : ∀ n : ℕ, ∀ x ∈ S, ∀ y ∈ S, code n x = code n y →
      dist x y ≤ (2:ℝ)^n * dist (F n x) (F n y))
    (hb : ∀ n, ∀ x ∈ S, ‖F n x‖ ≤ R)
    (hf : ∀ n, ∀ x ∈ S, (radix E I:ℝ)^n * |f (F n x)| ≤ C) :
    μ S = 0 := by
  letI := FiniteDimensional.proper ℝ E
  apply Measure.absolutelyContinuous_isAddHaarMeasure μ (haus E)
  apply small (b:=haus E (closedBall (0:E) (‖v‖+R))) measure_closedBall_lt_top.ne
  intro n
  apply word_bound n (code n) (F n) _ (hl n)
  have hN : 0 < radix E I ^ n := by
    have hi := Fintype.card_pos (α:=I)
    unfold radix
    positivity
  rw [←Nat.cast_pow]
  apply slab (haus E) f hc v d hv R C hd hp hN
  · rintro _ ⟨x,hx,rfl⟩
    exact hb n x hx
  · rintro _ ⟨x,hx,rfl⟩
    rw [Nat.cast_pow]
    exact hf n x hx

end MAIS.CoinLine.Parity.Packing
