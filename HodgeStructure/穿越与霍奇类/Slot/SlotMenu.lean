import SlotMoment

noncomputable section
open Finset
namespace SlotCharge

theorem pointBound (z : ℝ) : 12 * max z 0 ≤ (z+3)^2 := by
  rcases le_total 0 z with h|h
  · rw [max_eq_left h]
    nlinarith [sq_nonneg (z-3)]
  · rw [max_eq_right h,mul_zero]
    exact sq_nonneg _

theorem momentBound {X : Type} [Fintype X] (w f : X → ℝ)
    {n : ℝ} (hn : 9 ≤ n) (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x * f x = 0)
    (h2 : ∑ x, w x * (f x)^2 = n * ∑ x, w x) :
    6 * (∑ x, w x * max (f x) 0) ≤ n * ∑ x, w x := by
  have hp : (0:ℝ) ≤ ∑ x, w x := sum_nonneg (fun i _ => hw i)
  have h : 12 * (∑ x, w x * max (f x) 0) ≤
      ∑ x, (w x * (f x)^2 + 6*(w x * f x) + 9*w x) := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i _
    linarith [mul_le_mul_of_nonneg_left (pointBound (f i)) (hw i)]
  rw [sum_add_distrib,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,h1,h2] at h
  linarith [mul_le_mul_of_nonneg_right hn hp]

theorem menu {ι : Type} [Fintype ι] [DecidableEq ι]
    {p : Finset (Finset ι)} {a b : ℝ}
    (hb : b = 0 ∨ 4 < Fintype.card ι) (hp : ∀ s ∈ p, s.card = 2)
    (hn : 9 ≤ p.card) (hw : ∀ x : Word ι, 0 ≤ mass a b x) :
    6 * (∑ x, mass a b x * max (read p x) 0) ≤
      (p.card : ℝ) * ∑ x : Word ι, mass a b x :=
  momentBound _ _ (by exact_mod_cast hn) hw
    (firstMoment a hb hp) (secondMoment a hb hp)

def value (x y u v : ℝ) : ℝ := x*y + x*u + x*v + y*u + y*v + u*v

theorem fourSigns (x y u v : Bool) :
    4*max (value (sign x) (sign y) (sign u) (sign v)) 0 =
      3*(1 + value (sign x) (sign y) (sign u) (sign v) + sign x*sign y*sign u*sign v) := by
  cases x <;> cases y <;> cases u <;> cases v <;> norm_num [value,sign]

theorem fourTotal {X : Type} [Fintype X] (w : X → ℝ) (a b c d : X → Bool)
    (f : X → ℝ) (hf : ∀ i, f i = value (sign (a i)) (sign (b i)) (sign (c i)) (sign (d i)))
    (h1 : ∑ i, w i * f i = 0) :
    4*(∑ i, w i * max (f i) 0) =
     3*((∑ i, w i) + ∑ i, w i * (sign (a i)*sign (b i)*sign (c i)*sign (d i))) := by
  have e : (∑ i, w i) = (∑ i, w i) + ∑ i, w i * f i := by rw [h1,add_zero]
  rw [e]
  rw [← sum_add_distrib,← sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [hf]
  linarith only [congrArg (fun z => w i * z) (fourSigns (a i) (b i) (c i) (d i))]

end SlotCharge
