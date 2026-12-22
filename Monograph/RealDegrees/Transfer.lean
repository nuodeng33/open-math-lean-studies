module

public import RealDegrees.Program
import all MatrixCertificates.MultiplicationThirtyRel

/-! Parametricity transfers the same circuit to centers, secants, and arbitrary real weights. -/
@[expose] public section

namespace MultiplicationBudget.RealDegrees
open Degree30 Polynomial

section
variable {A B : Type*} (P : A → B → Prop)
variable {u : List (List A)} {v : List (List B)}

lemma lookup_related (h : List.Forall₂ (List.Forall₂ P) u v) (k : ℕ) :
    List.Forall₂ P (u[k]?.getD []) (v[k]?.getD []) := by
  induction h generalizing k with
  | nil => simp
  | cons h _ ih => cases k with
    | zero => exact h
    | succ k => exact ih k

variable [Zero A] [One A] [Add A] [Mul A] [Zero B] [One B] [Add B] [Mul B]
variable (zero : P 0 0) (one : P 1 1)
variable (add : ∀ ⦃a b c d⦄, P a b → P c d → P (a+c) (b+d))
variable (mul : ∀ ⦃a b c d⦄, P a b → P c d → P (a*c) (b*d))
variable (a : ℕ → A) (b : ℕ → B) (h : ∀ i, P (a i) (b i))

include add mul h in
omit [Zero A] [Zero B] [One A] [One B] in
lemma combine_rel (g : List.Forall₂ (List.Forall₂ P) u v) (l : Form) :
    List.Forall₂ P (combine a u l) (combine b v l) := by
  induction l with
  | nil => exact .nil
  | cons x l ih =>
    obtain ⟨k,j⟩ := x
    cases j
    · exact padd_rel P add (lookup_related P g k) ih
    · exact padd_rel P add (pscale_rel P mul (h _) (lookup_related P g k)) ih

include zero add mul h in
omit [One A] [One B] in
lemma run_rel (g : List.Forall₂ (List.Forall₂ P) u v) (out : Form) (t : Word) :
    List.Forall₂ P (run a out t u) (run b out t v) := by
  induction t generalizing u v with
  | nil => exact combine_rel P add mul a b h g out
  | cons x t ih =>
    obtain ⟨l,r⟩ := x
    exact ih (.cons (pmul_rel P zero add mul (combine_rel P add mul a b h g l)
      (combine_rel P add mul a b h g r)) g)

include zero one add mul h in
theorem coeffs_rel (c : Program) : List.Forall₂ P (coeffs c a) (coeffs c b) :=
  run_rel P zero add mul a b h
    (.cons (.cons zero (.cons one .nil)) (.cons (.cons one .nil) .nil)) c.output c.word

include zero one add mul h in
theorem values_rel (c : Program) {n : ℕ} (i : Fin n) : P (values c a i) (values c b i) :=
  getD_rel P zero (coeffs_rel P zero one add mul a b h c) i.val

end

def size (c : Program) : ℕ := (coeffs c (fun _ => (0:ℕ))).length

theorem length_eq (c : Program) (w : ℕ → ℝ) : (coeffs c w).length = size c :=
  (coeffs_rel (fun (_ : ℝ) (_ : ℕ) => True) trivial trivial
    (fun {_ _ _ _} _ _ => trivial) (fun {_ _ _ _} _ _ => trivial) w (fun _ => 0) (fun _ => trivial) c).length_eq

theorem matches_poly {c : Program} {r : ℕ} (hc : size c ≤ r+1)
    (w : ℕ → ℝ) (q : ℝ[X]) (hq : q.natDegree ≤ r)
    (h : ∀ i : Fin (r+1), values c w i = q.coeff i.val) :
    readPoly (coeffs c w) = q := by
  ext i
  rw [read_coeff]
  by_cases hi : i < r+1
  · exact h ⟨i,hi⟩
  · rw [List.getElem?_eq_none (by rw [length_eq]; omega),coeff_eq_zero_of_natDegree_lt (by omega)]
    rfl

end MultiplicationBudget.RealDegrees
