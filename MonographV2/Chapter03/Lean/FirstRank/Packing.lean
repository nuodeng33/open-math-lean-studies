import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-! A row of a matrix over F₁₀₁ is stored in base 2²⁴. A row of
left multipliers is stored in base 128. All digit bounds are checked
before computing the matrix action. -/
namespace MultiplicationBudget.BReflection.FirstRank
open Matrix
noncomputable section
set_option maxHeartbeats 440000
set_option maxRecDepth 20000

abbrev K₁ := ZMod 101
abbrev B : ℕ := 16777216
def digit (a i : ℕ) := (a/B^i)%B
def byte (a i : ℕ) := (a/128^i)%128
def Limit (a k : ℕ) := ∀ i : ℕ, digit a i ≤ k

lemma digit_succ (a i : ℕ) : digit a (i+1) = digit (a/B) i := by
  simp only [digit,pow_succ',Nat.div_div_eq_div_mul]
lemma byte_succ (a i : ℕ) : byte a (i+1) = byte (a/128) i := by
  simp only [byte,pow_succ',Nat.div_div_eq_div_mul]
lemma digit_zero (a : ℕ) : digit a 0 = a%B := by simp [digit]
lemma digit_nul (i : ℕ) : digit 0 i = 0 := by simp [digit]
lemma limit_tail {a k : ℕ} (h : Limit a k) : Limit (a/B) k :=
  fun i => by rw [←digit_succ]; exact h _
lemma limit_mono {a k b : ℕ} (h : Limit a k) (hb : k ≤ b) : Limit a b :=
  fun i => (h i).trans hb

lemma digit_bit (a b i : ℕ) : digit (a &&& b) i = digit a i &&& digit b i := by
  have h : B = 2^24 := by decide
  simp only [digit,h,← pow_mul,Nat.and_div_two_pow,Nat.and_mod_two_pow]

lemma repeated {k : ℕ} (h : k < B) :
    ∀ d m : ℕ, m+k*B^d = B*m+k → Limit m k := by
  intro d
  induction d with
  | zero =>
    intro m hm
    rw [pow_zero,mul_one] at hm
    have he : m=0 := by unfold B at *; omega
    intro i
    rw [he,digit_nul]; omega
  | succ d ih =>
    intro m hm
    rw [pow_succ,← mul_assoc] at hm
    have h₁ : m%B=k := by unfold B at *; omega
    have h₂ : m/B+k*B^d=B*(m/B)+k := by unfold B at *; omega
    intro i
    cases i with
    | zero => rw [digit_zero,h₁]
    | succ i => rw [digit_succ]; exact ih _ h₂ _

lemma limit_mask {k m x : ℕ} (hm : Limit m k) (h : x &&& m = x) : Limit x k := by
  intro i
  rw [←h,digit_bit]
  exact Nat.le_trans Nat.and_le_right (hm i)

lemma split_word (a x y : ℕ) (h : a*(x%B)+y%B < B) :
    (a*x+y)%B = a*(x%B)+y%B ∧ (a*x+y)/B = a*(x/B)+y/B := by
  have e : a*x+y=a*(x%B)+y%B+B*(a*(x/B)+y/B) := by
    calc
      a*x+y=a*(x%B+B*(x/B))+(y%B+B*(y/B)) := by rw [Nat.mod_add_div,Nat.mod_add_div]
      _ = _ := by ring
  rw [e]
  unfold B at *
  omega

lemma digit_linear {u v x y : ℕ} (a : ℕ) (hx : Limit x u) (hy : Limit y v)
    (h : a*u+v < B) (i : ℕ) :
    digit (a*x+y) i = a*digit x i + digit y i := by
  induction i generalizing x y with
  | zero =>
    rw [digit_zero,digit_zero,digit_zero]
    have h₁ : x%B ≤ u := (digit_zero x) ▸ hx 0
    have h₂ : y%B ≤ v := (digit_zero y) ▸ hy 0
    exact (split_word _ _ _ (lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_left _ h₁) h₂) h)).1
  | succ i ih =>
    have h₁ : x%B ≤ u := (digit_zero x) ▸ hx 0
    have h₂ : y%B ≤ v := (digit_zero y) ▸ hy 0
    have e := (split_word _ _ _ (lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_left _ h₁) h₂) h)).2
    rw [digit_succ,digit_succ,digit_succ,e]
    exact ih (limit_tail hx) (limit_tail hy)

lemma digit_diag (r i : ℕ) : digit (B^r) i = if i = r then 1 else 0 := by
  induction i generalizing r with
  | zero =>
    cases r with
    | zero => decide
    | succ n => rw [digit_zero,pow_succ,Nat.mul_mod_left,ite_eq_right (Nat.succ_ne_zero _).symm]
  | succ i ih =>
    rw [digit_succ]
    cases r with
    | zero =>
      rw [pow_zero,show 1/B=0 from rfl,digit_nul,ite_eq_right (Nat.succ_ne_zero _)]
    | succ n =>
      rw [pow_succ,Nat.mul_div_cancel _ (by decide : 0 < B),ih]
      simp only [Nat.succ_inj]

lemma limit_diag (r : ℕ) : Limit (B^r) 1 := by
  intro i
  rw [digit_diag]
  split <;> omega

def combine : List ℕ → ℕ → ℕ
  | [],_ => 0
  | x::xs,a => a%128*x + combine xs (a/128)

lemma limit_combine (xs : List ℕ) (hx : ∀ x ∈ xs, Limit x 127) (hn : xs.length ≤ 619) (a : ℕ) :
    Limit (combine xs a) (xs.length*16129) := by
  induction xs generalizing a with
  | nil => intro i; rw [combine,digit_nul]; omega
  | cons x xs ih =>
    rw [List.length_cons] at hn
    have hd := hx x (by simp)
    have hr := ih (fun z hz => hx z (List.mem_cons_of_mem _ hz)) (by omega) (a/128)
    have h₁ : a%128 ≤ 127 := by omega
    have h₂ : a%128*127+xs.length*16129 < B := by unfold B; omega
    intro i
    rw [combine,List.length_cons,digit_linear _ hd hr h₂]
    exact (Nat.add_le_add (Nat.mul_le_mul h₁ (hd i)) (hr i)).trans (by omega)

def nth : List ℕ → ℕ → ℕ
  | [],_ => 0
  | x::_,0 => x
  | _::xs,i+1 => nth xs i

lemma combine_eq (xs : List ℕ) (hx : ∀ x ∈ xs, Limit x 127)
    (n : ℕ) (hl : xs.length = n) (hn : n ≤ 619) (a i : ℕ) :
    digit (combine xs a) i =
      ∑ j : Fin n, byte a j.val * digit (nth xs j.val) i := by
  induction xs generalizing n a with
  | nil => simp at hl; subst n; simp [combine,digit_nul]
  | cons x xs ih =>
    rw [List.length_cons] at hl
    subst n
    have ht : ∀ t ∈ xs, Limit t 127 := fun t h => hx t (List.mem_cons_of_mem _ h)
    have hd := hx x (by simp)
    have hr := limit_combine xs ht (by omega) (a/128)
    have h₂ : a%128*127+xs.length*16129 < B := by unfold B; omega
    rw [combine,digit_linear _ hd hr h₂,Fin.sum_univ_succ,ih ht xs.length rfl (by omega)]
    simp only [Fin.val_zero,Fin.val_succ,nth,byte_succ]
    rw [show byte a 0 = a%128 by simp [byte]]

def mask7 : ℕ := 127 * ((B^465-1)/(B-1))
def mask16 : ℕ := 65535 * ((B^465-1)/(B-1))

lemma mask7_limit : Limit mask7 127 := repeated (by decide) 465 _ (by decide +kernel)
lemma mask16_limit : Limit mask16 65535 := repeated (by decide) 465 _ (by decide +kernel)

def Good (xs : List ℕ) (i a q : ℕ) : Prop :=
  (q &&& mask16 = q) ∧ combine xs a = 101*q+B^i

def packet (xs : List ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | _,[] => true
  | i,(a,q)::ws =>
    ((q &&& mask16) == q) && (combine xs a == 101*q+B^i) && packet xs (i+1) ws

theorem packet_ok (xs : List ℕ) {i : ℕ} {ws : List (ℕ × ℕ)} (h : packet xs i ws)
    (j : ℕ) (lo : i ≤ j) (hi : j < i+ws.length) : ∃ a q, Good xs j a q := by
  induction ws generalizing i with
  | nil => simp at hi;omega
  | cons e ws ih =>
    obtain ⟨a,q⟩ := e
    rw [List.length_cons] at hi
    simp only [packet,Bool.and_eq_true,beq_iff_eq] at h
    by_cases he : i = j
    · subst j
      exact ⟨a,q,h.1⟩
    exact ih h.2 (by omega) (by omega)

theorem left_check (xs : List ℕ) (hl : xs.length = 619)
    (hb : ∀ x ∈ xs, x &&& mask7 = x)
    (M : Matrix (Fin 619) (Fin 465) K₁)
    (hM : ∀ i j, M i j = (digit (nth xs i.val) j.val : K₁))
    (h : ∀ i : Fin 465, ∃ a q, Good xs i.val a q) :
    ∃ L : Matrix (Fin 465) (Fin 619) K₁, L*M=1 := by
  choose a q ha using h
  let L : Matrix (Fin 465) (Fin 619) K₁ := fun i j => (byte (a i) j.val : K₁)
  refine ⟨L,?_⟩
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  have hk := limit_mask mask16_limit (ha i).1
  have he := combine_eq xs (fun x hx => limit_mask mask7_limit (hb x hx))
    619 hl le_rfl (a i) j.val
  rw [(ha i).2,digit_linear _ hk (limit_diag i.val) (by decide),digit_diag] at he
  have ht := congrArg (Nat.cast : ℕ → K₁) he
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sum] at ht
  rw [show (↑(101 : ℕ) : K₁) = 0 from ZMod.natCast_self _,zero_mul,zero_add] at ht
  simp only [hM,L]
  rw [←ht]
  by_cases e : i = j
  · subst j
    simp
  · have hj : j.val ≠ i.val := fun h => e (Fin.ext h.symm)
    simp only [ite_eq_right e,ite_eq_right hj,Nat.cast_zero]

#print axioms digit_linear
#print axioms combine_eq
#print axioms left_check
end
end MultiplicationBudget.BReflection.FirstRank
