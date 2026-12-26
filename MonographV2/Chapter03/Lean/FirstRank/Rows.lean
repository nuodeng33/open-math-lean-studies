import FirstRank.Packing
import Mathlib.Tactic.NormNum
/-! A sparse homogeneous polynomial records all three exponents.
Its coefficient matrix and its direct evaluation agree over any
characteristic-zero field. No coefficient is read off from a residue
matrix without also checking the original integer row. -/
namespace MultiplicationBudget.BReflection.FirstRank
open Matrix
noncomputable section
set_option maxHeartbeats 520000
set_option maxRecDepth 18000

structure Monom where
  a : ℕ
  k : ℕ
  u : ℕ
  deriving DecidableEq

def Monom.plus (e t : Monom) : Monom := ⟨e.a+t.a,e.k+t.k,e.u+t.u⟩
def idx (e : Monom) : ℕ := e.a*(61-e.a)/2 + e.k
def expAt (table j : ℕ) : Monom :=
  let b := table >>> (15*j)
  ⟨b%32,(b/32)%32,(b/1024)%32⟩

structure Term where
  e : Monom
  c : ℤ
  deriving DecidableEq

abbrev Form := List Term
def shift (s : Monom) (p : Form) : Form := p.map fun t => ⟨s.plus t.e,t.c⟩

def coeff : Form → ℕ → ℤ
  | [],_ => 0
  | t::p,j => (if j = idx t.e then t.c else 0) + coeff p j

def word : Form → ℕ
  | [] => 0
  | t::p => (t.c%101).toNat * B^(idx t.e) + word p

lemma limit_word (p : Form) (h : p.length ≤ 105) : Limit (word p) (100*p.length) := by
  induction p with
  | nil => intro i; rw [word,digit_nul];omega
  | cons t p ih =>
    rw [List.length_cons] at h
    have ht := ih (by omega)
    let c := (t.c % 101).toNat
    have hc : c ≤ 100 := by unfold c;omega
    have hB : c*1 + 100*p.length < B := by unfold B;omega
    intro i
    rw [word,List.length_cons,digit_linear c (limit_diag _) ht hB]
    exact (Nat.add_le_add (Nat.mul_le_mul hc (limit_diag _ i)) (ht i)).trans (by omega)

lemma digit_word (p : Form) (h : p.length ≤ 105) (j : ℕ) :
    (digit (word p) j : K₁) = (coeff p j : K₁) := by
  induction p with
  | nil => rw [word,digit_nul,coeff,Nat.cast_zero,Int.cast_zero]
  | cons t p ih =>
    rw [List.length_cons] at h
    have ht := limit_word p (by omega)
    let c := (t.c % 101).toNat
    have hc : c ≤ 100 := by unfold c;omega
    have he : (c : K₁) = (t.c : K₁) := by
      rw [←Int.cast_natCast c,show (c : ℤ) = t.c%101 from Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
      exact ZMod.intCast_mod _ _
    have hB : c*1 + 100*p.length < B := by unfold B;omega
    rw [word,digit_linear c (limit_diag _) ht hB,Nat.cast_add,ih (by omega),coeff,Int.cast_add,digit_diag]
    by_cases hj : j=idx t.e
    · rw [ite_eq_left hj,ite_eq_left hj,mul_one,he]
    · rw [ite_eq_right hj,ite_eq_right hj,mul_zero,Nat.cast_zero,Int.cast_zero]

variable {F : Type} [CommRing F]

def mono (a k u : F) (e : Monom) := a^e.a*k^e.k*u^e.u
def eval (a k u : F) : Form → F
  | [] => 0
  | t::p => (t.c : F) * mono a k u t.e + eval a k u p

theorem eval_shift (a k u : F) (s : Monom) (p : Form) :
    eval a k u (shift s p) = mono a k u s * eval a k u p := by
  induction p with
  | nil => simp [shift,eval]
  | cons t p ih =>
    change (t.c:F) * mono a k u (s.plus t.e) + eval a k u (shift s p) = _
    rw [ih,eval]
    simp only [mono,Monom.plus,pow_add]
    ring

def valid (table : ℕ) (t : Term) : Prop :=
  idx t.e < 465 ∧ expAt table (idx t.e) = t.e

instance (table : ℕ) (t : Term) : Decidable (valid table t) := by
  unfold valid
  infer_instance

def vector (table : ℕ) (a k u : F) (j : Fin 465) := mono a k u (expAt table j.val)

theorem eval_sum (table : ℕ) (a k u : F) (p : Form) (h : ∀ t ∈ p, valid table t) :
    (∑ j : Fin 465, (coeff p j.val : F)*vector table a k u j) = eval a k u p := by
  induction p with
  | nil => simp [coeff,eval]
  | cons t p ih =>
    obtain ⟨ht,he⟩ := h t (by simp)
    let i : Fin 465 := ⟨idx t.e,ht⟩
    simp only [coeff,Int.cast_add,add_mul,Finset.sum_add_distrib,eval]
    rw [ih (fun v hv => h v (List.mem_cons_of_mem _ hv)),Finset.sum_eq_single i]
    · rw [ite_eq_left (show i.val = idx t.e from rfl)]
      simp only [vector,i,he]
    · intro j _ hji
      rw [ite_eq_right (fun h => hji (Fin.ext h)),Int.cast_zero,zero_mul]
    · simp

structure Offset where
  tag : Fin 3
  step : Monom

def expanded (g : Fin 3 → Form) (s : Offset) := shift s.step (g s.tag)
def rows (g : Fin 3 → Form) (ls : List Offset) := ls.map (expanded g)
def getRow : List Form → ℕ → Form
  | [],_ => []
  | p::_,0 => p
  | _::ps,i+1 => getRow ps i

theorem get_mem (ps : List Form) (i : ℕ) (hi : i < ps.length) : getRow ps i ∈ ps := by
  induction ps generalizing i with
  | nil => simp at hi
  | cons p ps ih =>
    cases i with
    | zero => simp [getRow]
    | succ i =>
      rw [List.length_cons] at hi
      exact List.mem_cons_of_mem _ (ih i (by omega))

theorem word_at (ps : List Form) (i : ℕ) :
    nth (ps.map word) i = word (getRow ps i) := by
  induction ps generalizing i with
  | nil => simp [nth,getRow,word]
  | cons p ps ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

def formMatrix (ps : List Form) : Matrix (Fin 619) (Fin 465) ℤ :=
  fun i j => coeff (getRow ps i.val) j.val

theorem matrix_mod (ps : List Form) (hl : ps.length=619)
    (ht : ∀ p ∈ ps, p.length ≤ 105) (i : Fin 619) (j : Fin 465) :
    (formMatrix ps).map (Int.castRingHom K₁) i j =
      (digit (nth (ps.map word) i.val) j.val : K₁) := by
  rw [word_at,digit_word _ (ht _ (get_mem ps i.val (by rw [hl];exact i.isLt)))]
  rfl

theorem matrix_vanish (g : Fin 3 → Form) (ls : List Offset) (table : ℕ)
    (hl : (rows g ls).length = 619)
    (ht : ∀ p ∈ rows g ls, ∀ t ∈ p, valid table t)
    (a k u : F) (hg : ∀ i, eval a k u (g i) = 0) :
    (formMatrix (rows g ls)).map (Int.castRingHom F) *ᵥ vector table a k u = 0 := by
  funext i
  have hm := get_mem (rows g ls) i.val (by rw [hl];exact i.isLt)
  change (∑ j : Fin 465, (coeff (getRow (rows g ls) i.val) j.val : F)*vector table a k u j) = 0
  rw [eval_sum _ _ _ _ _ (ht _ hm)]
  obtain ⟨s,_,hs⟩ := List.mem_map.mp hm
  rw [←hs,expanded,eval_shift,hg,mul_zero]

#print axioms matrix_mod
#print axioms matrix_vanish
end
end MultiplicationBudget.BReflection.FirstRank
