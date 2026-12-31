import PolarJetClear
import Mathlib.Tactic.Ring

namespace PolarJet

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

structure Change (S : Submodule R V) (a : R) (p : ℕ) (f : V →+ V) where
  base : R
  nil : ∀ x : V, (base-a)^(p+1) • x = 0
  linear : ∀ x, f (base • x) = base • f x
  inside : ∀ z ∈ S, f z ∈ S

variable {S : Submodule R V} {a : R} {p m : ℕ} {f : V →+ V}

theorem commute_pow (C : Change S a p f) (x : V) (i : ℕ) :
    f (C.base^i • x) = C.base^i • f x := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ',mul_smul,mul_smul,C.linear,ih]

theorem return_nil (C : Change S a p f) (x : V) : (a-C.base)^(p+1) • x = 0 := by
  rw [← neg_sub,neg_pow, mul_smul,C.nil,smul_zero]

theorem one_change (C : Change S a p f) {x : V} (h : a^m • x ∈ S) :
    a^(m+2*p) • f x ∈ S := by
  have h1 := any_lift S h (C.nil x)
  have h2 := C.inside _ h1
  rw [commute_pow C] at h2
  rw [show m+2*p = m+p+p by omega]
  exact any_lift S h2 (return_nil C _)

def route {I : Type*} (op : I → (V →+ V)) (x : V) : List I → V
  | [] => x
  | i::L => op i (route op x L)

theorem chain_change {I : Type*} {op : I → (V →+ V)}
    (C : ∀ i, Change S a p (op i)) {x : V} (h : a^m • x ∈ S) (L : List I) :
    a^(m+2*p*L.length) • route op x L ∈ S := by
  induction L with
  | nil => simpa only [route,List.length_nil,Nat.mul_zero,Nat.add_zero] using h
  | cons i K ih =>
    rw [route,List.length_cons,Nat.mul_add,Nat.mul_one,← Nat.add_assoc]
    exact one_change (C i) ih

def bound (m p : ℕ) := m + 2*p*(p+1) + 1

theorem cost_cap {I : Type*} {op : I → (V →+ V)}
    (C : ∀ i, Change S a p (op i)) {x : V} (h : a^m • x ∈ S) (L : List I)
    (len : L.length ≤ p+1) : a^(bound m p) • route op x L ∈ S := by
  apply increase S (chain_change C h L)
  unfold bound
  exact Nat.le.step (Nat.add_le_add_left (Nat.mul_le_mul_left _ len) m)

end PolarJet
