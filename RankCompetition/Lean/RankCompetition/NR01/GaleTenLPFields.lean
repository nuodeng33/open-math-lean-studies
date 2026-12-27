module

public import RankCompetition.NR01.GaleTenLPData
public import RankCompetition.NR01.GaleCarry
public import RankCompetition.NR01.CapRectangle

/-!
# Bit fields for independent integer inequalities
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify.Triples

open Gale.Bits
set_option maxHeartbeats 1000000

variable {n j a b x y t : ℕ}

theorem dot_eq (n : ℕ) : dots n = rep 32 n := rfl

theorem dot_at (hj : j < n) : get 32 (dots n) j = 1 := by
  have h := get_rep_mul (show 1 < (2:ℕ)^32 by decide) hj
  rwa [mul_one,← dot_eq] at h

theorem dot_lit (hj : j < n) : hit (32*j) (dots n) := by
  have h := get_bit (show 0 < 32 by decide) (dots n) j
  rw [dot_at hj,add_zero] at h
  exact h.symm

theorem get_mask {m v : ℕ} (hj : j < n) (hv : v < 2^32) (h : m &&& (dots n * v) = m) :
    get 32 m j ≤ v := by
  have e := congrArg (fun z => get 32 z j) h
  change get 32 (m &&& _) j = _ at e
  rw [get_and,dot_eq,get_rep_mul hv hj] at e
  exact le_trans e.ge Nat.and_le_right

theorem get_const_mul {u c : ℕ} (hj : j < n)
    (hu : ∀ i < n, get 32 x i ≤ u) (hc : c*u < 2^32) :
    get 32 (c*x) j = c * get 32 x j := by
  induction c generalizing j with
  | zero => simp [Gale.Bits.get]
  | succ c ih =>
    have h₀ : c*u < 2^32 := by rw [Nat.succ_mul] at hc; omega
    have bound (i : ℕ) (hi : i < n) : get 32 (c*x) i + get 32 x i < 2^32 := by
      rw [ih hi h₀,← Nat.succ_mul]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left (c+1) (hu i hi)) hc
    rw [Nat.succ_mul,Nat.succ_mul,get_sum bound hj,ih hj h₀]

theorem get_xor (x y j : ℕ) :
    get 32 (x ^^^ y) j = (get 32 x j ^^^ get 32 y j) := by
  simp only [Gale.Bits.get,Nat.shiftRight_eq_div_pow,Nat.xor_div_two_pow,Nat.xor_mod_two_pow]

theorem inv_eq {k : ℕ} (hx : x < 2^k) : (x ^^^ (2^k-1)) + x = 2^k-1 := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by omega
    subst x
    decide
  | succ k ih =>
    rw [pow_succ] at hx ⊢
    have h := ih (x:=x/2) (by omega)
    have hz : 0 < (2:ℕ)^k := by positivity
    have ht : (2^k*2-1)/2 = 2^k-1 := by omega
    have hr : (x ^^^ (2^k*2-1))/2 = x/2 ^^^ (2^k-1) := by rw [Nat.xor_div_two,ht]
    have hj := Nat.xor_mod_two_eq_one (a:=x) (b:=2^k*2-1)
    omega

theorem beats_gt (hj : j < n) (ha : ∀ i < n, get 32 a i ≤ 30720)
    (hb : ∀ i < n, get 32 b i ≤ 30720)
    (h : hit (32*j) (beats (dots n) a b)) :
    3 * get 32 b j < get 32 a j := by
  let q := 3*b ^^^ (dots n * 2147483647)
  have eq (i : ℕ) (hi : i < n) : get 32 q i + 3 * get 32 b i = 2147483647 := by
    unfold q
    rw [get_xor, get_const_mul hi hb (by decide),dot_eq,
      get_rep_mul (by decide : 2147483647 < (2:ℕ)^32) hi]
    exact inv_eq (k:=31) (by have := hb i hi;omega)
  have lim (i : ℕ) (hi : i < n) : get 32 a i + get 32 q i < 2^32 := by
    have := ha i hi
    have := eq i hi
    omega
  have hh := (hit_both.mp h).1
  change ((a+q) >>> 31).testBit (32*j) = true at hh
  rw [Nat.testBit_shiftRight,add_comm 31,← get_bit (show 31 < 32 by decide),get_sum lim hj] at hh
  have he := eq j hj
  by_contra! hn
  have hm : get 32 a j + get 32 q j < 2^31 := by omega
  rw [Nat.testBit_lt_two_pow hm] at hh
  contradiction

theorem total_at {α : Type*} (s : List α) (f : α → ℕ)
    (h : ∀ x ∈ s, ∀ i < n, get 32 (f x) i ≤ 30) (hl : s.length ≤ 1024) (hj : j < n) :
    get 32 (s.foldr (fun x b => f x + b) 0) j = (s.map fun x => get 32 (f x) j).sum ∧
      get 32 (s.foldr (fun x b => f x + b) 0) j ≤ 30*s.length := by
  induction s generalizing j with
  | nil => simp [Gale.Bits.get]
  | cons a s ih =>
    have ih' (i : ℕ) (hi : i < n) := ih (j:=i)
      (fun x hx => h x (List.mem_cons_of_mem _ hx)) (by simp only [List.length_cons] at hl;omega) hi
    have hh := h a List.mem_cons_self
    have bound (i : ℕ) (hi : i < n) :
        get 32 (f a) i + get 32 (s.foldr (fun x b => f x + b) 0) i < 2^32 := by
      have := hh i hi
      have := (ih' i hi).2
      simp only [List.length_cons] at hl
      omega
    rw [List.foldr_cons,get_sum bound hj,List.map_cons,List.sum_cons,List.length_cons]
    have := (ih' j hj).2
    exact ⟨congrArg (_ + ·) (ih' j hj).1,by have := hh j hj;omega⟩

end RankCompetition.NR01.Odd.Ten.Verify.Triples
