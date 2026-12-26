module
public import BReflection.WidePacketArithmetic
public import Mathlib.Algebra.BigOperators.Fin

/-!
A layer permutes whole base-2^64 digits by a set of disjoint transpositions.
Its masks act on arbitrary packed vectors. The possible source and destination
positions depend only on the layer and never on coefficients.
-/
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

theorem digit_lt (z i : ℕ) : digit z i < B := Nat.mod_lt _ (by decide)

theorem digit_nil (i : ℕ) : digit 0 i = 0 := by simp [digit]

theorem digit_xor (a b i : ℕ) :
    digit (a ^^^ b) i = digit a i ^^^ digit b i := by
  have h : B = 2^64 := by decide
  simp only [digit, h, ← pow_mul, Nat.xor_div_two_pow, Nat.xor_mod_two_pow]

theorem digit_left (x t i : ℕ) : digit (x*B^t) i =
    if i < t then 0 else digit x (i-t) := by
  induction t generalizing i with
  | zero => simp
  | succ t ih =>
    rw [pow_succ,←mul_assoc]
    cases i with
    | zero => simp [digit_zero]
    | succ i =>
      rw [digit_succ,Nat.mul_div_cancel _ (by decide : 0 < B),ih]
      simp only [Nat.succ_lt_succ_iff, Nat.succ_sub_succ_eq_sub]

theorem digit_left_exact (x i t : ℕ) : digit (x*B^t) (i+t) = digit x i := by
  rw [digit_left, ite_eq_right (by omega), Nat.add_sub_cancel]

theorem digit_right (x t i : ℕ) : digit (x/B^t) i = digit x (i+t) := by
  simp only [digit,Nat.div_div_eq_div_mul,←pow_add,Nat.add_comm t i]

theorem digit_large {x d : ℕ} (h : x < B^d) {i : ℕ} (hi : d ≤ i) : digit x i = 0 := by
  have hx : x < B^i := lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide : 0 < B) hi)
  simp only [digit,Nat.div_eq_of_lt hx,Nat.zero_mod]

theorem digit_lin {u v x y : ℕ} (a : ℕ) (hx : Bound x u) (hy : Bound y v)
    (h : a*u+v < B) (i : ℕ) :
    digit (a*x+y) i = a*digit x i + digit y i := by
  induction i generalizing x y with
  | zero =>
    have le := Nat.add_le_add (Nat.mul_le_mul_left a (bound_head hx)) (bound_head hy)
    simp only [digit_zero]
    exact (muladd_split _ _ _ (Nat.lt_of_le_of_lt le h)).1
  | succ i ih =>
    have le := Nat.add_le_add (Nat.mul_le_mul_left a (bound_head hx)) (bound_head hy)
    rw [digit_succ, (muladd_split _ _ _ (Nat.lt_of_le_of_lt le h)).2, digit_succ, digit_succ]
    exact ih (bound_tail hx) (bound_tail hy)

theorem digit_mask {m : ℕ} (h : Bound m 1) (x i : ℕ) :
    digit (x &&& ((B-1)*m)) i = if digit m i = 1 then digit x i else 0 := by
  have hd := digit_lin (B-1) h (bound_zero 0) (by decide) i
  simp only [Nat.add_zero,digit_nil] at hd
  rw [digit_and,hd]
  by_cases e : digit m i = 1
  · rw [ite_eq_left e,e,mul_one]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (n:=64) (digit_lt x i)
  · have hz : digit m i = 0 := by have := h i; omega
    rw [ite_eq_right e,hz,mul_zero,Nat.and_zero]

structure Layer where
  step : ℕ
  low : ℕ

def Layer.high (g : Layer) : ℕ := g.low * B^g.step
def Layer.Safe (g : Layer) (d : ℕ) : Prop :=
  Bound g.low 1 ∧ g.low &&& g.high = 0 ∧ g.high < B^d
def Layer.delta (g : Layer) (x : ℕ) : ℕ :=
  (x ^^^ (x / B^g.step)) &&& ((B-1)*g.low)
def Layer.act (g : Layer) (x : ℕ) : ℕ :=
  (x ^^^ g.delta x) ^^^ (g.delta x * B^g.step)
def Layer.slot (g : Layer) (i : ℕ) : ℕ :=
  if digit g.low i = 1 then i+g.step else
  if digit g.high i = 1 then i-g.step else i

variable {g : Layer} {d : ℕ}

theorem Layer.disjoint (h : g.Safe d) (i : ℕ) (lo : digit g.low i = 1)
    (hi : digit g.high i = 1) : False := by
  have e := congrArg (fun x => digit x i) h.2.1
  simp only [digit_and, lo, hi, Nat.and_self, digit_nil] at e
  contradiction

theorem Layer.high_at (g : Layer) (i : ℕ) :
    digit g.high (i+g.step) = digit g.low i := digit_left_exact ..

theorem Layer.down {i : ℕ} (hi : digit g.high i = 1) : g.step ≤ i ∧ digit g.low (i-g.step) = 1 := by
  rw [Layer.high,digit_left] at hi
  split at hi
  · contradiction
  · exact ⟨by omega,hi⟩

theorem Layer.slot_lt (h : g.Safe d) {i : ℕ} (hi : i < d) : g.slot i < d := by
  unfold Layer.slot
  split
  · rename_i lo
    by_contra! hn
    have hz := digit_large h.2.2 hn
    rw [g.high_at,lo] at hz
    contradiction
  · split <;> omega

theorem Layer.twice (h : g.Safe d) (i : ℕ) : g.slot (g.slot i) = i := by
  by_cases lo : digit g.low i = 1
  · have first : g.slot i = i+g.step := ite_eq_left lo
    have hi : digit g.high (i+g.step) = 1 := (g.high_at i).trans lo
    have e : digit g.low (i+g.step) ≠ 1 := fun hh => Layer.disjoint h _ hh hi
    rw [first,Layer.slot,ite_eq_right e,ite_eq_left hi,Nat.add_sub_cancel]
  by_cases hi : digit g.high i = 1
  · have first : g.slot i = i-g.step := by rw [Layer.slot,ite_eq_right lo,ite_eq_left hi]
    obtain ⟨h₁,h₂⟩ := Layer.down hi
    rw [first,Layer.slot,ite_eq_left h₂,Nat.sub_add_cancel h₁]
  have he : g.slot i = i := by rw [Layer.slot,ite_eq_right lo,ite_eq_right hi]
  rw [he,he]

theorem Layer.delta_at (h : g.Safe d) (x i : ℕ) :
    digit (g.delta x) i = if digit g.low i = 1 then digit x i ^^^ digit x (i+g.step) else 0 := by
  rw [Layer.delta,digit_mask h.1,digit_xor,digit_right]

theorem Layer.apply_digit (h : g.Safe d) (x i : ℕ) :
    digit (g.act x) i = digit x (g.slot i) := by
  rw [Layer.act,digit_xor,digit_xor,Layer.delta_at h,Layer.slot]
  by_cases hi : digit g.high i = 1
  · have lo : digit g.low i ≠ 1 := fun e => Layer.disjoint h i e hi
    obtain ⟨hm,hk⟩ := Layer.down hi
    rw [ite_eq_right lo,ite_eq_right lo,ite_eq_left hi,digit_left,ite_eq_right (not_lt_of_ge hm),
      Layer.delta_at h,ite_eq_left hk,Nat.sub_add_cancel hm,Nat.xor_zero,
      Nat.xor_comm (digit x (i-g.step)),←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  have hz : digit (g.delta x * B^g.step) i = 0 := by
    rw [digit_left]
    split
    · rfl
    · rename_i hm
      have hlow : digit g.low (i-g.step) ≠ 1 := by
        rw [Layer.high,digit_left,ite_eq_right hm] at hi
        exact hi
      rw [Layer.delta_at h,ite_eq_right hlow]
  rw [hz,Nat.xor_zero,ite_eq_right hi]
  split
  · rw [←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  · rw [Nat.xor_zero]

def Layer.perm (h : g.Safe d) : Equiv.Perm (Fin d) where
  toFun i := ⟨g.slot i,Layer.slot_lt h i.isLt⟩
  invFun i := ⟨g.slot i,Layer.slot_lt h i.isLt⟩
  left_inv i := Fin.ext (Layer.twice h i)
  right_inv i := Fin.ext (Layer.twice h i)

#print axioms digit_mask
#print axioms Layer.twice
#print axioms Layer.apply_digit
#print axioms Layer.perm
end MultiplicationBudget.BReflection.TransferWide.Packet
