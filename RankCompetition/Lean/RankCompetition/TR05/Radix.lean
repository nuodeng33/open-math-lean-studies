module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic.Linarith

/-!
Pack a nonnegative integer row into one natural number. The size field
bounds the sum of the coefficients. Arithmetic checks use ordinary kernel
reduction. The interpretation works for arbitrary real kernel vectors.
-/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.TR05.Radix

structure Word where
  bits : ℕ
  size : ℕ

def zero : Word := ⟨0,0⟩
def atom (B j : ℕ) : Word := ⟨B ^ j,1⟩
def plus (u v : Word) : Word := ⟨u.bits + v.bits,u.size + v.size⟩
def scale (a : ℕ) (u : Word) : Word := ⟨a * u.bits,a * u.size⟩

def dropDigit : List ℕ → List ℕ
  | [] => []
  | 0 :: l => dropDigit l
  | (i+1) :: l => i :: dropDigit l

theorem digit_le (l : List ℕ) : (dropDigit l).length ≤ l.length := by
  induction l with
  | nil => simp [dropDigit]
  | cons i l ih =>
    cases i <;> simp only [dropDigit,List.length_cons] <;> omega

theorem split_bits (B : ℕ) (l : List ℕ) :
    (l.map (B ^ ·)).sum =
      l.count 0 + B * ((dropDigit l).map (B ^ ·)).sum := by
  induction l with
  | nil => simp [dropDigit]
  | cons i l ih =>
    cases i <;> simp [dropDigit,ih,pow_succ',mul_add] <;> omega

theorem split_eval (z : ℕ → ℝ) (l : List ℕ) :
    (l.map z).sum = l.count 0 * z 0 + ((dropDigit l).map (fun i => z (i+1))).sum := by
  induction l with
  | nil => simp [dropDigit]
  | cons i l ih =>
    cases i <;> simp [dropDigit,ih,add_mul] <;> linarith

theorem eval_bits {B : ℕ} (hB : 1 < B) (n : ℕ)
    (l k : List ℕ) (hl : l.length < B) (hk : k.length < B)
    (el : (l.map (B ^ ·)).sum = n) (ek : (k.map (B ^ ·)).sum = n)
    (z : ℕ → ℝ) : (l.map z).sum = (k.map z).sum := by
  induction n using Nat.strong_induction_on generalizing l k z with
  | ind n ih =>
    by_cases hn : n = 0
    · have nil (s : List ℕ) (h : (s.map (B ^ ·)).sum = n) : s = [] := by
        cases s with
        | nil => rfl
        | cons i s =>
          rw [List.map_cons,List.sum_cons,hn] at h
          have : 0 < B ^ i := Nat.pow_pos (by omega)
          omega
      rw [nil l el,nil k ek]
    rw [split_bits] at el ek
    have hc : l.count 0 = k.count 0 := by
      have h := congrArg (· % B) (el.trans ek.symm)
      rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (lt_of_le_of_lt (List.count_le_length ..) hl),
        Nat.mod_eq_of_lt (lt_of_le_of_lt (List.count_le_length ..) hk)] at h
      exact h
    rw [hc] at el
    have he := Nat.eq_of_mul_eq_mul_left (show 0 < B by omega)
      (Nat.add_left_cancel (el.trans ek.symm))
    rw [split_eval,split_eval z k,hc]
    congr 1
    apply ih _ _ _ _ (lt_of_le_of_lt (digit_le l) hl) (lt_of_le_of_lt (digit_le k) hk)
      rfl he.symm
    have := Nat.mul_le_mul_right ((dropDigit l).map (B ^ ·)).sum hB
    omega

def Spells (B : ℕ) (z : ℕ → ℝ) (w : Word) (x : ℝ) : Prop :=
  ∃ l : List ℕ, l.length = w.size ∧ (l.map (B ^ ·)).sum = w.bits ∧ (l.map z).sum = x

namespace Spells
variable {B : ℕ} {z : ℕ → ℝ} {u v : Word} {x y : ℝ}

theorem nil : Spells B z zero 0 := ⟨[],rfl,rfl,rfl⟩

theorem one (i : ℕ) : Spells B z (atom B i) (z i) :=
  ⟨[i],rfl,by simp [atom],by simp⟩

theorem add (hx : Spells B z u x) (hy : Spells B z v y) :
    Spells B z (plus u v) (x+y) := by
  obtain ⟨l,hl,el,hx⟩ := hx
  obtain ⟨s,hs,es,hy⟩ := hy
  exact ⟨l++s,by simp [hl,hs,plus],by simp [el,es,plus],by simp [hx,hy]⟩

theorem mul (hx : Spells B z u x) (a : ℕ) : Spells B z (scale a u) (a*x) := by
  induction a with
  | zero => simpa [scale,zero] using (nil (B:=B) (z:=z))
  | succ a ih =>
    simpa [scale,plus,Nat.succ_mul,add_mul] using ih.add hx

theorem agree (hx : Spells B z u x) (hy : Spells B z v y)
    (hB : 1 < B) (hu : u.size < B) (hv : v.size < B)
    (h : u.bits = v.bits) : x = y := by
  obtain ⟨l,hl,el,rfl⟩ := hx
  obtain ⟨s,hs,es,rfl⟩ := hy
  exact eval_bits hB _ _ _ (hl.symm ▸ hu) (hs.symm ▸ hv) el (es.trans h.symm) z

end Spells
end RankCompetition.TR05.Radix
