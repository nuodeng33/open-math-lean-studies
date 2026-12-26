module

public import TensorFrontiers.TR10.Cubic.Upper.Det
public import TensorFrontiers.TR10.Cubic.Upper.Primitive

/-! Edge cancellations for the mixed term. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Upper

variable {α κ : Type} [Fintype α]

def flux (θ : α → Vec) (p f : κ → α → ℂ) (u : κ) : Vec :=
  fun r => ∑ v, p u v * θ v r * f u v

def Balanced (θ : α → Vec) (p : κ → α → ℂ) : Prop :=
  ∀ u r, (∑ v, p u v * θ v r) = 0

def CommonWeight (p f g h : κ → α → ℂ) : Prop :=
  ∀ i j, ∃ l : α → ℂ, ∀ u, p u i ≠ 0 → p u j ≠ 0 → ∃ b : ℂ,
    ∀ v, p u v ≠ 0 →
      ((f u i - f u j) * (g u i - g u j)) * h u v = l v + b

variable {θ : α → Vec} {p f g h : κ → α → ℂ}

theorem eval_flux (x : Vec) (θ : α → Vec) (p f : κ → α → ℂ) (u : κ) :
    eval x (flux θ p f u) = ∑ v, p u v * eval x (θ v) * f u v := by
  unfold eval flux
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro v _
  ring

theorem Balanced.eval_zero (hp : Balanced θ p) (x : Vec) (u : κ) :
    (∑ v, p u v * eval x (θ v)) = 0 := by
  unfold eval
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  simp only [mul_left_comm (p u _) (x i), ← Finset.mul_sum, hp u i, mul_zero]

theorem Balanced.extract (hp : Balanced θ p) {l : α → ℂ} {u : κ} {a b : ℂ}
    (hl : ∀ v, p u v ≠ 0 → a * h u v = l v + b) (x : Vec) :
    a * eval x (flux θ p h u) = ∑ v, p u v * (eval x (θ v) * l v) := by
  rw [eval_flux, Finset.mul_sum]
  calc
    _ = ∑ v, (p u v * (eval x (θ v) * l v) + p u v * eval x (θ v) * b) := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : p u v = 0
      · simp [hv]
      rw [mul_left_comm a, hl v hv]
      ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hp.eval_zero, zero_mul, add_zero]

theorem pair_diff (s x y : α → ℂ) (hs : ∑ i, s i = 0) :
    ∑ i, ∑ j, s i * s j * ((x i - x j)*(y i - y j)) =
      -2 * (∑ i, s i * x i) * (∑ j, s j * y j) := by
  let X := ∑ i, s i * x i
  let Y := ∑ i, s i * y i
  let C := ∑ i, s i * x i * y i
  calc
    _ = ∑ i, (s i * C - s i * x i * Y - s i * y i * X) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← add_zero (s i * C - s i * x i * Y - s i * y i * X),
        ← mul_zero (s i * x i * y i), ← hs]
      unfold C X Y
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, hs, zero_mul]
      unfold X Y
      ring

variable [Fintype κ] {c : κ → ℂ}

theorem edge_sum (hc : cubes c p = 0) (hp : Balanced θ p) (hw : CommonWeight p f g h)
    (i j : α) (z : Vec) :
    (∑ u, c u * p u i * p u j *
      (((f u i - f u j) * (g u i - g u j)) * eval z (flux θ p h u))) = 0 := by
  obtain ⟨l,hl⟩ := hw i j
  calc
    _ = ∑ u, ∑ v, (c u * p u i * p u j * p u v) * (eval z (θ v) * l v) := by
      apply Finset.sum_congr rfl
      intro u _
      by_cases hi : p u i = 0
      · simp [hi]
      by_cases hj : p u j = 0
      · simp [hj]
      obtain ⟨b,hb⟩ := hl u hi hj
      rw [hp.extract hb z, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro v _
      rw [← Finset.sum_mul]
      change cubes c p i j v * _ = 0
      rw [hc]
      simp

theorem moment_first (hc : cubes c p = 0) (hp : Balanced θ p) (hw : CommonWeight p f g h)
    (x z : Vec) :
    moment c (flux θ p f) (flux θ p g) (flux θ p h) x x z = 0 := by
  apply (mul_eq_zero.mp (show -2 * moment c (flux θ p f) (flux θ p g) (flux θ p h) x x z = 0
    from ?_)).resolve_left (by norm_num)
  unfold moment
  rw [Finset.mul_sum]
  calc
    _ = ∑ u, ∑ i, ∑ j, eval x (θ i) * eval x (θ j) *
        (c u * p u i * p u j *
          (((f u i - f u j) * (g u i - g u j)) * eval z (flux θ p h u))) := by
      apply Finset.sum_congr rfl
      intro u _
      let s : α → ℂ := fun i => p u i * eval x (θ i)
      have he := pair_diff s (f u) (g u) (hp.eval_zero x u)
      rw [eval_flux x θ p f, eval_flux x θ p g]
      calc
        _ = (∑ i, ∑ j, s i * s j * ((f u i - f u j)*(g u i - g u j))) *
            (c u * eval z (flux θ p h u)) := by rw [he]; unfold s; ring
        _ = _ := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          unfold s
          ring
    _ = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro j _
      rw [← Finset.mul_sum, edge_sum hc hp hw, mul_zero]

theorem moment_alternates (hc : cubes c p = 0) (hp : Balanced θ p)
    (hw : CommonWeight p f g h) (hv : CommonWeight p g h f) :
    Alternates c (flux θ p f) (flux θ p g) (flux θ p h) := by
  refine ⟨moment_first hc hp hw, ?_⟩
  intro x y
  rw [moment₁₂, moment₂₃]
  exact moment_first hc hp hv y x

end TensorFrontiers.TR10.Cubic.Upper
