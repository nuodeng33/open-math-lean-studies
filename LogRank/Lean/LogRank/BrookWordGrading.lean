module

public import LogRank.BrookWordBase

/-! The augmentation ideal of a finite shuffle table and its powers. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook.ShuffleRing

open Finset Matrix Moment
open scoped Classical

variable {I : Type} [Fintype I] {T : ShuffleTable I}
variable {s t d : ℕ} {a b : ShuffleRing T}

/-- All coordinates strictly below this degree vanish. -/
def Above (s : ℕ) (a : ShuffleRing T) : Prop :=
  ∀ w, T.deg w < s → a.entries w = 0

theorem above_zero (a : ShuffleRing T) : Above 0 a :=
  fun _ h => False.elim (Nat.not_lt_zero _ h)

theorem Above.mul (ha : Above s a) (hb : Above t b) : Above (s+t) (a*b) := by
  intro w hw
  rw [entries_mul]
  change (∑ u : I × I, T.mat w u * (a.entries u.1 * b.entries u.2)) = 0
  apply sum_eq_zero
  rintro ⟨i,j⟩ _
  by_cases hi : T.deg i < s
  · simp only [ha i hi,zero_mul,mul_zero]
  by_cases hj : T.deg j < t
  · simp only [hb j hj,mul_zero]
  rw [T.degree i j w (by omega),zero_mul]

theorem Above.pow (ha : Above s a) (n : ℕ) : Above (n*s) (a^n) := by
  induction n with
  | zero => rw [zero_mul]; exact above_zero _
  | succ n ih => rw [Nat.succ_mul,pow_succ]; exact ih.mul ha

def filtration (T : ShuffleTable I) (s : ℕ) : Ideal (ShuffleRing T) where
  carrier := {a | Above s a}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy w hw
    change x.entries w + y.entries w = 0
    rw [hx w hw,hy w hw,zero_add]
  smul_mem' := by
    intro r x hx
    change Above s (r*x)
    simpa only [zero_add] using (above_zero r).mul (show Above s x from hx)

theorem filtration_mul (T : ShuffleTable I) (s t : ℕ) :
    filtration T s * filtration T t ≤ filtration T (s+t) :=
  Ideal.mul_le.mpr fun _ hx _ hy => Above.mul hx hy

theorem entries_nil_mul (x y : ShuffleRing T) :
    (x*y).entries T.nil = x.entries T.nil * y.entries T.nil := by
  simp only [entries_mul,mulVec,dotProduct,Fintype.sum_prod_type,tens]
  rw [sum_eq_single T.nil]
  · simp [T.unit]
  · intro i _ hi
    refine sum_eq_zero fun j _ => ?_
    have hz := (T.deg_zero T.nil).mpr rfl
    have hn := mt (T.deg_zero i).mp hi
    rw [T.degree i j T.nil (by omega),zero_mul]
  · simp

def constant (T : ShuffleTable I) : ShuffleRing T →ₐ[ℝ] ℝ where
  toFun x := x.entries T.nil
  map_one' := by simp [entries_one]
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' := entries_nil_mul
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one,entries_smul,entries_one]
    simp

def positive (T : ShuffleTable I) : Ideal (ShuffleRing T) :=
  RingHom.ker (constant T).toRingHom

theorem mem_positive : a ∈ positive T ↔ a.entries T.nil = 0 := Iff.rfl

theorem positive_le (T : ShuffleTable I) : positive T ≤ filtration T 1 := by
  intro x hx w hw
  rw [(T.deg_zero w).mp (by omega)]
  exact hx

theorem positive_pow_le (T : ShuffleTable I) (n : ℕ) :
    positive T ^ n ≤ filtration T n := by
  induction n with
  | zero => exact fun x _ => above_zero x
  | succ n ih =>
    rw [pow_succ]
    exact Ideal.mul_le.mpr fun _ hx _ hy => Above.mul (ih hx) (positive_le T hy)

theorem positive_pow_bot (T : ShuffleTable I) (hd : ∀ i, T.deg i ≤ d) :
    positive T ^ (d+1) = ⊥ := by
  apply le_bot_iff.mp
  intro x hx
  have h : Above (d+1) x := positive_pow_le T _ hx
  change x = 0
  exact ext fun i => h i (Nat.lt_succ_of_le (hd i))

end LogRank.Square.Fast.Brook.ShuffleRing
