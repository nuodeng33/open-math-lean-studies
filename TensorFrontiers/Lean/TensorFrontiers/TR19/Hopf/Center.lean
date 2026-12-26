module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Linarith

/-! Successive midpoints give a center with a uniform diameter bound for a prescribed maximum length. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TensorFrontiers.TR19.Hopf

abbrev Point (n : ℕ) := Fin n → ℝ

variable {n : ℕ}

def mid (x y : (Point n)) : (Point n) := fun j => (x j + y j)/2

theorem mid_dist (x y z : (Point n)) :
    dist (mid x y) z ≤ (dist x z + dist y z) / 2 := by
  rw [dist_eq_norm (mid x y) z]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  have hx := dist_le_pi_dist x z j
  have hy := dist_le_pi_dist y z j
  rw [Real.dist_eq,abs_le] at hx hy
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_le]
  unfold mid
  constructor <;> linarith

def centre : List (Point n) → (Point n)
  | [] => 0
  | [x] => x
  | x::y::l => mid x (centre (y::l))

theorem centre_single (x : (Point n)) : centre [x] = x := rfl

theorem centre_neg (l : List (Point n)) : centre (l.map Neg.neg) = -centre l := by
  induction l with
  | nil => simp [centre]
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y l =>
      change mid (-x) (centre ((y::l).map Neg.neg)) = -mid x (centre (y::l))
      rw [ih]
      funext j
      simp only [mid, Pi.neg_apply]
      ring

def MidClosed (K : Set (Point n)) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, mid x y ∈ K

theorem centre_mem {K : Set (Point n)} (hK : MidClosed K) {l : List (Point n)}
    (hn : l ≠ []) (h : ∀ x ∈ l, x ∈ K) : centre l ∈ K := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    cases l with
    | nil => exact h x (by simp)
    | cons y l =>
      exact hK x (h x (by simp)) _ (ih (List.cons_ne_nil y l)
        (fun a ha => h a (List.mem_cons_of_mem _ ha)))

theorem ball_mid (x : (Point n)) (D : ℝ) : MidClosed (Metric.closedBall x D) := by
  intro y hy z hz
  rw [Metric.mem_closedBall] at hy hz ⊢
  exact (mid_dist y z x).trans (by linarith)

variable {l : List (Point n)} {D : ℝ} {y : (Point n)}

theorem centre_bound (hD : 0 ≤ D) (hy : y ∈ l) (h : ∀ x ∈ l, dist x y ≤ D) :
    dist (centre l) y ≤ D - (1/2 : ℝ)^l.length * D := by
  induction l with
  | nil => simp at hy
  | cons x l ih =>
    cases l with
    | nil =>
      obtain rfl := List.mem_singleton.mp hy
      simp only [centre, dist_self, List.length_singleton, pow_one]
      linarith
    | cons z l =>
      have hz (v : (Point n)) (hv : v ∈ z::l) := h v (List.mem_cons_of_mem _ hv)
      change dist (mid x (centre (z::l))) y ≤ D - (1/2 : ℝ)^((z::l).length+1) * D
      refine (mid_dist _ _ _).trans ?_
      rw [pow_succ]
      rcases List.mem_cons.mp hy with rfl|ht
      · have hc : centre (z::l) ∈ Metric.closedBall y D :=
          centre_mem (ball_mid _ _) (List.cons_ne_nil z l)
            (fun v hv => Metric.mem_closedBall.mpr (hz v hv))
        rw [Metric.mem_closedBall] at hc
        have hp : (1/2 : ℝ)^(z::l).length ≤ 1 :=
          pow_le_one₀ (by norm_num) (by norm_num)
        rw [dist_self]
        linarith [mul_le_mul_of_nonneg_right hp hD]
      have hx := h x (by simp)
      linarith [ih ht hz]

def rate (k : ℕ) : ℝ := 1-(1/2)^k

theorem rate_nonnegative (k : ℕ) : 0 ≤ rate k :=
  sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))

theorem rate_lt_one (k : ℕ) : rate k < 1 :=
  sub_lt_self _ (by positivity)

theorem centre_shrink (hD : 0 ≤ D) (hy : y ∈ l) (h : ∀ x ∈ l, dist x y ≤ D)
    (hk : l.length ≤ n) : dist (centre l) y ≤ rate n*D := by
  have hp : (1/2 : ℝ)^n ≤ (1/2 : ℝ)^l.length :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  unfold rate
  linarith [centre_bound hD hy h,mul_le_mul_of_nonneg_right hp hD]

end TensorFrontiers.TR19.Hopf
