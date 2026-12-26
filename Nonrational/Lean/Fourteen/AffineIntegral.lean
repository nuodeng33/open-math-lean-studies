module

public import Fourteen.Basic
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Tactic.Ring

/-! # Exact integer verification of a corrected incidence table -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Fourteen.Integral

abbrev Row := Fin 5 → ℤ

def product (a b : Row) : ℤ :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 + a 4 * b 4

def form (a : Row) : Form where
  toFun z := a 0 * z 0 + a 1 * z 1 + a 2 * z 2 + a 3 * z 3 + a 4 * z 4
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma eval (a b : Row) : form a (fun k ↦ (b k : ℝ)) = (product a b : ℝ) := by
  simp only [form, product, LinearMap.coe_mk, AddHom.coe_mk, Int.cast_add, Int.cast_mul]

def correct (bit : Bool) (v c : ℤ) : Bool :=
  if bit then decide (v = c) else decide (c < v)

lemma checked {bit : Bool} {c : ℤ} {a b : Row} (h : correct bit (product a b) c = true) :
    if bit then form a (fun k ↦ (b k : ℝ)) - c = 0 else 0 < form a (fun k ↦ (b k : ℝ)) - c := by
  unfold correct at h
  rw [eval]
  split
  · next hz =>
      rw [ite_eq_left hz, decide_eq_true_eq] at h
      rw [h, sub_self]
  · next hz =>
      rw [ite_eq_right hz, decide_eq_true_eq] at h
      exact sub_pos.mpr (Int.cast_lt.mpr h)

end Fourteen.Integral
