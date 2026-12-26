module

public import TR03.Projection
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Finite quadrature of the Gaussian fourth moment. Signed vertices
supply the pairings, with a two-unit correction on every coordinate axis. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Angle
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Sq ι} {S : Finset ι} {r d j : ℕ}

def sign (x : ι → Bool) (i : ι) : ℝ := if x i then 1 else -1

def turns (i : ι) (x : ι → Bool) : ι → Bool :=
  fun j => if j=i then !(x j) else x j

def flip (i : ι) : Equiv.Perm (ι → Bool) :=
  Function.Involutive.toPerm (turns i) (by intro x; ext j; by_cases hj : j=i <;> simp [turns,hj])

omit [Fintype ι] in
theorem sign_flip (i j : ι) (x : ι → Bool) :
    sign (flip i x) j = if j=i then -sign x j else sign x j := by
  change sign (turns i x) j = _
  by_cases he : j=i
  · subst j
    cases h : x i <;> simp [sign,turns,h]
  simp [sign,turns,he]

abbrev count (ι : Type) [Fintype ι] [DecidableEq ι] : ℝ := Fintype.card (ι → Bool)

theorem count_pos (ι : Type) [Fintype ι] [DecidableEq ι] : 0 < count ι :=
  Nat.cast_pos.mpr Fintype.card_pos

def rule (f : (ι → ℝ) → ℝ) : ℝ :=
  (∑ x : ι → Bool, f (sign x)) + count ι * 2 * ∑ i : ι, f (Pi.single i 1)

theorem rule_mono {f g : (ι → ℝ) → ℝ} (h : ∀ z, f z ≤ g z) : rule f ≤ rule g :=
  add_le_add (sum_le_sum fun _ _ => h _) <|
    mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => h _) (by have := count_pos ι;positivity)

theorem rule_mul (a : ℝ) (f : (ι → ℝ) → ℝ) :
    rule (fun z => a*f z) = a * rule f := by
  rw [rule,rule,← mul_sum,← mul_sum]
  ring

theorem rule_sum {β : Type} (t : Finset β) (f : (ι → ℝ) → β → ℝ) :
    rule (fun z => ∑ i ∈ t, f z i) = ∑ i ∈ t, rule (fun z => f z i) := by
  simp only [rule,sum_add_distrib,← mul_sum]
  congr 1
  · exact sum_comm
  congr 1
  exact sum_comm

theorem signs_two (i j : ι) :
    (∑ x : ι → Bool, sign x i * sign x j) = if i=j then count ι else 0 := by
  by_cases h : i=j
  · subst j
    have he (x : ι → Bool) : sign x i * sign x i = 1 := by cases e : x i <;> simp [sign,e]
    simp [he,count]
  have he := Equiv.sum_comp (flip i) (fun x => sign x i * sign x j)
  simp only [sign_flip,ite_true,ite_eq_right (Ne.symm h),neg_mul,sum_neg_distrib] at he
  rw [ite_eq_right h]
  linarith


omit [Fintype ι] [DecidableEq ι] in
theorem sign_mul (x : ι → Bool) (i : ι) : sign x i * sign x i = 1 := by
  cases e : x i <;> simp [sign,e]

theorem signs_four (i j k l : ι) :
    rule (fun z => z i * z j * (z k * z l)) =
      count ι * ((if i=j then if k=l then 1 else 0 else 0) +
        (if i=k then if j=l then 1 else 0 else 0) +
        (if i=l then if j=k then 1 else 0 else 0)) := by
  have haxis : (∑ a : ι, (Pi.single a 1 : ι → ℝ) i * (Pi.single a 1 : ι → ℝ) j *
      ((Pi.single a 1 : ι → ℝ) k * (Pi.single a 1 : ι → ℝ) l)) =
      (if j=i then if k=i then if l=i then (1:ℝ) else 0 else 0 else 0) := by
    rw [sum_eq_single i]
    · by_cases a : j=i <;> by_cases b : k=i <;> by_cases c : l=i <;>
        simp [a,b,c]
    · intro a _ ha
      simp [Pi.single_apply,Ne.symm ha]
    simp
  rw [rule,haxis]
  by_cases h : i=j
  · subst j
    simp_rw [sign_mul,one_mul,signs_two]
    by_cases h' : i=k
    · subst k
      by_cases hl : i=l
      · subst l
        simp
        ring
      simp [hl,Ne.symm hl]
    simp [h',Ne.symm h']
  by_cases h' : i=k
  · subst k
    have e (x : ι → Bool) : sign x i * sign x j * (sign x i * sign x l) =
        sign x j * sign x l := by rw [mul_mul_mul_comm,sign_mul,one_mul]
    simp_rw [e,signs_two]
    by_cases hl : j=l
    · subst l
      simp [h, Ne.symm h]
    simp [h, Ne.symm h, hl]
  by_cases h'' : i=l
  · subst l
    have e (x : ι → Bool) : sign x i * sign x j * (sign x k * sign x i) =
        sign x j * sign x k := by rw [mul_comm (sign x k),mul_mul_mul_comm,sign_mul,one_mul]
    simp_rw [e,signs_two]
    by_cases hk : j=k
    · subst k
      simp [h, Ne.symm h]
    simp [h, h', Ne.symm h,hk]
  have he := Equiv.sum_comp (flip i)
    (fun x => sign x i * sign x j * (sign x k * sign x l))
  simp only [sign_flip,ite_true,ite_eq_right (Ne.symm h),ite_eq_right (Ne.symm h'),
    ite_eq_right (Ne.symm h''),neg_mul,sum_neg_distrib] at he
  simp only [ite_eq_right h,ite_eq_right h',ite_eq_right h'',ite_eq_right (Ne.symm h)]
  linarith


def quad (P : Sq ι) (z : ι → ℝ) := z ⬝ᵥ (P *ᵥ z)

omit [DecidableEq ι] in
theorem quad_expand (P : Sq ι) (z : ι → ℝ) :
    quad P z = ∑ i, ∑ j, P i j * (z i * z j) := by
  simp only [quad,dotProduct,mulVec,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem paired_rule (hp : Projection P) (i j : ι) :
    rule (fun z => z i * z j * quad P z) =
      count ι * ((if i=j then P.trace else 0) + 2 * P i j) := by
  have he (z : ι → ℝ) :
      z i * z j * quad P z = ∑ k, ∑ l, P k l * (z i*z j*(z k*z l)) := by
    rw [quad_expand]
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp_rw [he,rule_sum,rule_mul,signs_four]
  simp only [mul_add,sum_add_distrib,mul_ite,mul_zero,mul_one]
  by_cases hij : i=j
  · subst j
    simp [Matrix.trace,← sum_mul]
    ring
  simp [hij,hp.pair j i]
  ring


theorem rule_quad (hp : Projection P) :
    rule (fun z => (quad P z)^2) = count ι * (P.trace * (P.trace + 2)) := by
  have he (z : ι → ℝ) :
      quad P z ^ 2 = ∑ i, ∑ j, P i j * (z i*z j*quad P z) := by
    rw [sq]
    nth_rw 1 [quad_expand]
    simp only [sum_mul,mul_assoc]
  simp_rw [he,rule_sum,rule_mul,paired_rule hp]
  have hsum (i : ι) : (∑ j, P i j * (count ι * ((if i=j then P.trace else 0) + 2 * P i j))) =
      P i i * (count ι * (P.trace+2)) := by
    have hh : ∑ j, P i j * P i j = P i i := hp.row_sq i
    have hx (j : ι) : P i j * (count ι * (2*P i j)) = (2*count ι) * (P i j * P i j) := by ring
    simp only [mul_add,sum_add_distrib,hx,← mul_sum,hh,mul_ite,mul_zero]
    simp
    ring
  simp_rw [hsum]
  rw [← sum_mul]
  change P.trace * (count ι * (P.trace+2)) = _
  ring

end TR03.Angle
