import ReluResearch.Max7RealSamples
import Mathlib.Tactic

/-! Full two-hidden-layer integer architecture and exact removal of biases for
positively homogeneous targets. Both widths are arbitrary finite naturals. -/
namespace Max7.AffineTarget

open Max7.RealModel

structure Net (m n : ℕ) where
  w₁ : Fin m → Fin 7 → ℤ
  b₁ : Fin m → ℤ
  w₂ : Fin n → Fin m → ℤ
  b₂ : Fin n → ℤ
  w₃ : Fin n → ℤ
  b₃ : ℤ

def linear {k : ℕ} (w : Fin k → ℤ) (x : Fin k → ℝ) : ℝ :=
  ∑ i, (w i : ℝ) * x i

def relu (t : ℝ) : ℝ := max 0 t

def Net.first {m n} (N : Net m n) (x : Row) (i : Fin m) : ℝ :=
  relu (linear (N.w₁ i) x + N.b₁ i)
def Net.second {m n} (N : Net m n) (x : Row) (i : Fin n) : ℝ :=
  relu (linear (N.w₂ i) (N.first x) + N.b₂ i)
def Net.eval {m n} (N : Net m n) (x : Row) : ℝ :=
  linear N.w₃ (N.second x) + N.b₃
def Net.strip {m n} (N : Net m n) : Net m n :=
  { N with b₁ := 0, b₂ := 0, b₃ := 0 }

def linearBound {k} (w : Fin k → ℤ) (e : Fin k → ℝ) : ℝ :=
  ∑ i, |(w i : ℝ)| * e i

private theorem linear_diff {k} (w : Fin k → ℤ) (x y e : Fin k → ℝ)
    (h : ∀ i, |x i - y i| ≤ e i) :
    |linear w x - linear w y| ≤ linearBound w e := by
  simp only [linear, linearBound, ← Finset.sum_sub_distrib, ← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

private theorem hinge_diff (x y : ℝ) : |relu x - relu y| ≤ |x-y| := by
  unfold relu
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · simp [max_eq_right hx, max_eq_right hy]
  · simp [max_eq_right hx, max_eq_left hy, abs_of_nonneg hx,
      abs_of_nonneg (show 0 ≤ x - y by linarith)]
    linarith
  · simp [max_eq_left hx, max_eq_right hy, abs_of_nonneg hy,
      abs_of_nonpos (show x-y ≤ 0 by linarith)]
    linarith
  · simp [max_eq_left hx, max_eq_left hy]

private theorem with_bias (a b c : ℝ) : |a + c - b| ≤ |a-b| + |c| := by
  rw [show a+c-b=(a-b)+c by ring]
  exact abs_add_le _ _

/-- A uniform bound independent of input size; the same integer matrices are
used in the zero-bias network. -/
theorem bounded_bias_error {m n} (N : Net m n) :
    ∃ C : ℝ, ∀ x, |N.eval x - N.strip.eval x| ≤ C := by
  let e₁ : Fin m → ℝ := fun i => |(N.b₁ i : ℝ)|
  let e₂ : Fin n → ℝ := fun i => linearBound (N.w₂ i) e₁ + |(N.b₂ i : ℝ)|
  refine ⟨linearBound N.w₃ e₂ + |(N.b₃ : ℝ)|, fun x => ?_⟩
  have h₁ (i : Fin m) : |N.first x i - N.strip.first x i| ≤ e₁ i := by
    simp only [Net.first, Net.strip, Pi.zero_apply, Int.cast_zero, add_zero]
    exact (hinge_diff _ _).trans (by simp [e₁])
  have h₂ (i : Fin n) : |N.second x i - N.strip.second x i| ≤ e₂ i := by
    change |relu (linear _ _ + _) - relu (linear (N.w₂ i) (N.strip.first x) + (0 : ℤ))| ≤ _
    rw [Int.cast_zero, add_zero]
    exact (hinge_diff _ _).trans ((with_bias _ _ _).trans
      (add_le_add_right (linear_diff (N.w₂ i) _ _ _ h₁) _))
  change |linear _ _ + _ - (linear N.w₃ (N.strip.second x) + (0 : ℤ))| ≤ _
  rw [Int.cast_zero, add_zero]
  exact (with_bias _ _ _).trans (add_le_add_right (linear_diff N.w₃ _ _ _ h₂) _)

def homogeneous {k : ℕ} (f : (Fin k → ℝ) → ℝ) : Prop :=
  ∀ (x : Fin k → ℝ) (t : ℝ), 0 ≤ t → f (fun i => t * x i) = t * f x

private theorem linear_scale {k} (w : Fin k → ℤ) (t : ℝ) (x : Fin k → ℝ) :
    linear w (fun i => t * x i) = t * linear w x := by
  simp only [linear, Finset.mul_sum, mul_left_comm]

private theorem relu_scale (a : ℝ) {t : ℝ} (ht : 0 ≤ t) : relu (t*a) = t*relu a := by
  simpa [relu] using (mul_max_of_nonneg (a := t) 0 a ht).symm

theorem strip_homogeneous {m n} (N : Net m n) : homogeneous N.strip.eval := by
  intro x t ht
  have e₁ : N.strip.first (fun i => t*x i) = fun i => t*N.strip.first x i := by
    funext i
    simp [Net.first, Net.strip, linear_scale, relu_scale _ ht]
  have e₂ : N.strip.second (fun i => t*x i) = fun i => t*N.strip.second x i := by
    funext i
    change relu (linear _ (N.strip.first _) + (0:ℤ)) = t * relu (linear (N.w₂ i) (N.strip.first x) + (0:ℤ))
    rw [e₁, Int.cast_zero, add_zero, add_zero, linear_scale, relu_scale _ ht]
    rfl
  change linear _ (N.strip.second _) + (0:ℤ) = t * (linear N.w₃ (N.strip.second x) + (0:ℤ))
  rw [e₂, Int.cast_zero, add_zero, add_zero, linear_scale]
  rfl

theorem strip_exact {m n} (N : Net m n) {f : Map7}
    (hf : homogeneous f) (hN : ∀ x, N.eval x = f x) :
    ∀ x, N.strip.eval x = f x := by
  obtain ⟨C, bound⟩ := bounded_bias_error N
  have hC : 0 ≤ C := (abs_nonneg _).trans (bound 0)
  intro x
  by_contra hn
  have hp : 0 < |f x - N.strip.eval x| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hn))
  let t := (C+1) / |f x - N.strip.eval x|
  have ht : 0 ≤ t := (div_pos (by linarith) hp).le
  have h := bound (fun i => t*x i)
  rw [hN, hf x t ht, strip_homogeneous N x t ht, ← mul_sub, abs_mul, abs_of_nonneg ht] at h
  have he : t * |f x - N.strip.eval x| = C+1 := by
    dsimp [t]
    field_simp
  linarith

/-- Direct target. The number of units and every integral weight and bias are
quantified before the universal quantifier over all seven real inputs. -/
def TwiceMax7 : Prop :=
  ∃ (m n : ℕ) (N : Net m n), ∀ x : Row, N.eval x = 2 * realMax x

/-- This equivalence concerns all widths and all real inputs. Restricting the
available first-layer directions would be a further restriction. -/
theorem twiceMax7_iff_zero_bias : TwiceMax7 ↔
    ∃ (m n : ℕ) (N : Net m n), N.b₁ = 0 ∧ N.b₂ = 0 ∧ N.b₃ = 0 ∧
      ∀ x : Row, N.eval x = 2 * realMax x := by
  constructor
  · rintro ⟨m, n, N, h⟩
    refine ⟨m, n, N.strip, rfl, rfl, rfl, strip_exact N ?_ h⟩
    intro x t ht
    change 2 * realMax (fun i => t * x i) = t * (2 * realMax x)
    rw [Max7.RealSamples.realMax_posHom x t ht]
    ring
  · rintro ⟨m, n, N, _, _, _, h⟩
    exact ⟨m, n, N, h⟩

#print axioms twiceMax7_iff_zero_bias

end Max7.AffineTarget
