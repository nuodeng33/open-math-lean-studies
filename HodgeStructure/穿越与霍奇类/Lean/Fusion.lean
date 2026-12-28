import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Group
set_option autoImplicit false
namespace Fusion

/-! The two-well threshold, estimates on lifts of circle maps, and group
identities for the count of mergers. We do not formalize the geometric
reduction from sections to the trefoil group. -/

def cost (x y : ℝ) := (x^2+y^2-1)^2 + y^2

theorem barrier (y : ℝ) :
    cost 0 y = (y^2-(1:ℝ)/2)^2 + 3/4 := by
  unfold cost
  ring

theorem at_barrier (y : ℝ) :
    cost 0 y ≤ 3/4 ↔ y^2 = 1/2 := by
  rw [barrier]
  constructor
  · intro h
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero (le_antisymm
      (show (y^2-(1:ℝ)/2)^2 ≤ 0 by linarith) (sq_nonneg _)))
  · intro h
    rw [h]
    norm_num

theorem radial (s a : ℝ) :
    (s-1)^2 + a*s = (s-1+a/2)^2 + (a-a^2/4) := by ring

theorem crossing (a : ℝ) (h : a ≤ 1) :
    a-a^2/4 ≤ 3/4 := by nlinarith [sq_nonneg (a-1)]


def Crosses (B : ℝ) : Prop :=
  ∃ x y : ℝ → ℝ, ContinuousOn x (Set.Icc (-1) 1) ∧
    ContinuousOn y (Set.Icc (-1) 1) ∧
    x (-1) = -1 ∧ x 1 = 1 ∧ y (-1) = 0 ∧ y 1 = 0 ∧
    ∀ t ∈ Set.Icc (-1 : ℝ) 1, cost (x t) (y t) ≤ B

theorem meets_axis (x : ℝ → ℝ) (hx : ContinuousOn x (Set.Icc (-1) 1))
    (hl : x (-1) = -1) (hr : x 1 = 1) :
    ∃ t ∈ Set.Icc (-1 : ℝ) 1, x t = 0 := by
  exact intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1) hx
    (by rw [hl, hr]; exact ⟨by norm_num, by norm_num⟩ : (0:ℝ) ∈ Set.Icc (x (-1)) (x 1))

theorem forced_at_optimum {x y : ℝ → ℝ} (hx : ContinuousOn x (Set.Icc (-1) 1))
    (hl : x (-1) = -1) (hr : x 1 = 1)
    (h : ∀ t ∈ Set.Icc (-1 : ℝ) 1, cost (x t) (y t) ≤ 3/4) :
    ∃ t ∈ Set.Icc (-1 : ℝ) 1, x t = 0 ∧ (y t)^2=1/2 := by
  obtain ⟨t,ht,he⟩ := meets_axis x hx hl hr
  have hb := h t ht
  rw [he,at_barrier] at hb
  exact ⟨t,ht,he,hb⟩

theorem minimum (B : ℝ) : Crosses B ↔ 3/4 ≤ B := by
  constructor
  · rintro ⟨x,y,hx,_,hl,hr,_,_,hB⟩
    obtain ⟨t,ht,he⟩ := meets_axis x hx hl hr
    have hb := hB t ht
    rw [he,barrier] at hb
    linarith [sq_nonneg ((y t)^2-1/2)]
  · intro hB
    refine ⟨id,fun t => Real.sqrt (1/2-t^2),continuous_id.continuousOn,?_,rfl,rfl,?_,?_,?_⟩
    · exact (Continuous.sqrt (continuous_const.sub (continuous_id.pow 2))).continuousOn
    · exact Real.sqrt_eq_zero_of_nonpos (by norm_num)
    · exact Real.sqrt_eq_zero_of_nonpos (by norm_num)
    intro t ht
    change cost t (Real.sqrt (1/2-t^2)) ≤ B
    apply le_trans _ hB
    unfold cost
    by_cases hp : 0 ≤ 1/2-t^2
    · rw [Real.sq_sqrt hp]
      nlinarith [sq_nonneg t]
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hp)]
      have h' : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
      norm_num
      nlinarith [mul_nonneg (by linarith : 0 ≤ t^2-1/2) (sub_nonneg.mpr h')]

structure Lift (f : ℝ → ℝ) : Prop where
  strict : StrictMono f
  shift : ∀ t : ℝ, ∀ k : ℤ, f (t+k) = f t + k

theorem variation {f : ℝ → ℝ} (hf : Lift f) (x y : ℝ) :
    f x - x < f y - y + 1 := by
  have ha := Int.floor_le (x-y)
  have hb := Int.lt_floor_add_one (x-y)
  have g : x < y + (↑(⌊x-y⌋+1 : ℤ) : ℝ) := by push_cast; linarith
  have h := hf.strict g
  rw [hf.shift] at h
  push_cast at h
  linarith

theorem fixed_move {f : ℝ → ℝ} (hf : Lift f)
    {p : ℝ} (hp : f p = p) (x : ℝ) : |f x-x| < 1 := by
  rw [abs_lt]
  constructor <;> linarith [variation hf x p, variation hf p x]

theorem handle_move {f g : ℝ → ℝ} (hf : Lift f) (hg : Lift g) (u : ℝ) :
    |f (g u) - g (f u)| < 2 := by
  rw [abs_lt]
  constructor
  · linarith [variation hf u (g u), variation hg (f u) u]
  · linarith [variation hf (g u) u, variation hg u (f u)]

/-- Each step is a lift having a fixed point, or the displacement
g(f u) to f(g u) of a commutator. -/
inductive Moves : ℕ → ℕ → ℝ → ℝ → Prop
  | nil (t : ℝ) : Moves 0 0 t t
  | puncture {h r : ℕ} {s t p : ℝ} {f : ℝ → ℝ} :
      Moves h r s t → Lift f → f p = p → Moves h (r+1) s (f t)
  | handle {h r : ℕ} {s u : ℝ} {f g : ℝ → ℝ} :
      Moves h r s (g (f u)) → Lift f → Lift g → Moves (h+1) r s (f (g u))

theorem displacement {h r : ℕ} {s t : ℝ} (w : Moves h r s t) :
    s=t ∨ |t-s| < 2*(h:ℝ)+r := by
  induction w with
  | nil => exact Or.inl rfl
  | @puncture h r s t p f _ hf hp ih =>
    right
    have ha : |t-s| ≤ 2*(h:ℝ)+r := by
      rcases ih with e|l
      · simp only [e,sub_self,abs_zero]; positivity
      · exact le_of_lt l
    have hb := abs_add_le (f t-t) (t-s)
    rw [sub_add_sub_cancel] at hb
    push_cast
    linarith [fixed_move hf hp t]
  | @handle h r s u f g _ hf hg ih =>
    right
    have ha : |g (f u)-s| ≤ 2*(h:ℝ)+r := by
      rcases ih with e|l
      · simp only [e,sub_self,abs_zero]; positivity
      · exact le_of_lt l
    have hb := abs_add_le (f (g u)-g (f u)) (g (f u)-s)
    rw [sub_add_sub_cancel] at hb
    push_cast
    linarith [handle_move hf hg u]

/-- Start the rightmost meridian at a fixed point. r counts the
remaining meridian factors. -/
theorem count_points {h r : ℕ} (c : ℤ) (hc : c ≠ 0) (s : ℝ)
    (w : Moves h r s (s+c)) : c.natAbs + 2 ≤ 2*h + (r+1) := by
  rcases displacement w with hh|hl
  · have he : (c:ℝ) = 0 := by linarith
    exact (hc (by exact_mod_cast he)).elim
  · rw [add_sub_cancel_left] at hl
    have hi : |c| < 2*(h:ℤ)+r := by exact_mod_cast hl
    rw [← Int.natCast_natAbs] at hi
    omega

theorem sphere_three (s : ℝ) (r : ℕ) (w : Moves 0 r s (s+1)) :
    3 ≤ r+1 := by
  have hc := count_points (h:=0) (r:=r) 1 (by decide) s (by simpa using w)
  simpa using hc

section GroupPart
variable {G : Type} [Group G]

theorem trefoil (a b : G) (hb : a*b*a=b*a*b) :
    a^2 * b^2 * (a*b*a⁻¹)^2 = (a*b)^3 := by
  calc
    _ = a^2 * b * (b*a*b) * b * a⁻¹ := by simp only [pow_two]; group
    _ = a^2 * b * (a*b*a) * b * a⁻¹ := by rw [hb]
    _ = a * (a*b*a) * (b*a*b) * a⁻¹ := by simp only [pow_two]; group
    _ = a * (b*a*b) * (a*b*a) * a⁻¹ := by rw [hb]
    _ = (a*b)^3 := by rw [pow_succ, pow_two]; group

theorem merge_two (h a : G) (p q : ℕ) :
    h*a^p*h⁻¹*a^q = h*a^p*h⁻¹*(a^p)⁻¹*a^(p+q) := by
  rw [pow_add]
  group

end GroupPart
end Fusion
