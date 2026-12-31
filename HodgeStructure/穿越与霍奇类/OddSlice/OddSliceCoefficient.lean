import OddSliceTrace
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp

/-! The nonzero coefficient at the central fibre and the incidence with a conic. -/
namespace OddSlice
open Finset

section Fourier
variable {I A F : Type*} [DecidableEq I] [Fintype I] [AddCommGroup A]
    [DecidableEq A] [Fintype A] [Field F]

omit [DecidableEq A] in
theorem cancel (χ : A → F) (hm : ∀ x y, χ (x+y) = χ x * χ y)
    (hu : ∃ u, χ u ≠ 1) : ∑ x, χ x = 0 := by
  obtain ⟨u,hu⟩ := hu
  have h : ∑ x, χ (u+x) = ∑ x, χ x :=
    Fintype.sum_equiv (Equiv.addLeft u) _ _ (fun _ => rfl)
  simp_rw [hm] at h
  rw [← mul_sum] at h
  exact (mul_eq_zero.mp (show (χ u - 1) * (∑ x, χ x) = 0 by
    rw [sub_mul, h, one_mul, sub_self])).resolve_left (sub_ne_zero.mpr hu)

theorem single_factor (χ : A → F) (hχ : ∑ x, χ x = 0) (h0 : χ 0 = 1) (d : F) :
    (∑ x, χ x * (1 - if x = 0 then d else 0)) = -d := by
  simp only [mul_sub, mul_one, mul_ite, mul_zero, sum_sub_distrib, hχ]
  simp [h0]

/-- The intersection table is multiplied by the degree before summing. -/
theorem fourier [Nonempty I] (χ : I → A → F)
    (hm : ∀ i x y, χ i (x+y) = χ i x * χ i y) (h0 : ∀ i, χ i 0 = 1)
    (hu : ∀ i, ∃ u, χ i u ≠ 1) (d : F) :
    (∑ x : I → A, (∏ i, χ i (x i)) *
       (1 - ∏ i, (1 - if x i = 0 then d else 0))) = -((-d)^Fintype.card I) := by
  have hs (i : I) := cancel (χ i) (hm i) (hu i)
  have ha : (∑ x : I → A, ∏ i, χ i (x i)) = 0 := by
    rw [← Fintype.prod_sum (κ := fun _ : I => A) χ]
    simp [hs]
  have hb : (∑ x : I → A, ∏ i, χ i (x i) * (1 - if x i = 0 then d else 0)) =
      (-d)^Fintype.card I := by
    rw [← Fintype.prod_sum (κ := fun _ : I => A)
      (fun i x => χ i x * (1 - if x = 0 then d else 0))]
    simp_rw [fun i => single_factor (χ i) (hs i) (h0 i)]
    rw [prod_const, card_univ]
  simp only [mul_sub, mul_one, sum_sub_distrib, ha, zero_sub]
  simpa only [prod_mul_distrib] using congrArg Neg.neg hb

theorem nonzero [Nonempty I] (χ : I → A → F)
    (hm : ∀ i x y, χ i (x+y) = χ i x * χ i y) (h0 : ∀ i, χ i 0 = 1)
    (hu : ∀ i, ∃ u, χ i u ≠ 1) (d : F) (hd : d ≠ 0) :
    (∑ x : I → A, (∏ i, χ i (x i)) *
       (1 - ∏ i, (1 - if x i = 0 then d else 0))) ≠ 0 := by
  rw [fourier χ hm h0 hu d]
  exact neg_ne_zero.mpr (pow_ne_zero _ (neg_ne_zero.mpr hd))
end Fourier

section Conic
variable {F : Type*} [Field F]

def conic (A B T S : F) : F := 1 + T^2 + S^2 + S*B - T*A

theorem conic_chart (A B T i m : F) (hi : i^2 = -1) :
    conic A B T (i*T+m) = (2*i*m+i*B-A)*T + (1+m^2+m*B) := by
  unfold conic
  calc
    _ = (2*i*m+i*B-A)*T + (1+m^2+m*B) + (i^2+1)*T^2 := by ring
    _ = _ := by rw [hi, neg_add_cancel, zero_mul, add_zero]

theorem conic_inverse (A B T S i : F) (hi : i^2 = -1)
    (hn : 2*i*(S-i*T)+i*B-A ≠ 0) :
    conic A B T S = 0 ↔
    T = -(1+(S-i*T)^2+(S-i*T)*B) / (2*i*(S-i*T)+i*B-A) := by
  have h := conic_chart A B T i (S - i*T) hi
  rw [add_sub_cancel] at h
  rw [h, add_eq_zero_iff_eq_neg, mul_comm, eq_div_iff hn]

theorem conic_from_pencil (p : ℕ) (a b l m t s w : F) :
    1 + (t^2)^p + (s^2)^p + (s*w)^p -
      (dickson (t*l) (a*t^2) p + dickson (t*m) (b*t^2) p) = 0 ↔
    conic (dickson l a p + dickson m b p) (w^p) (t^p) (s^p) = 0 := by
  rw [conic_equation]
  rfl
end Conic
end OddSlice
