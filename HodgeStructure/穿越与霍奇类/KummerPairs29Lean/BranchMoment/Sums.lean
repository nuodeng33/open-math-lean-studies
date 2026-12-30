import BranchMoment.Moment

namespace BranchMoment

variable {R : Type} [Lean.Grind.CommRing R]
variable {ι : Type}

def total (w : ι → R) : List ι → R
  | [] => 0
  | i::is => w i + total w is

theorem lin (a b c : R) (u v w : ι → R) (D : List ι) :
    total (fun i => a*u i+b*v i+c*w i) D =
    a*total u D + b*total v D + c*total w D := by
  induction D with
  | nil => simp only [total]; grind
  | cons i is ih =>
    simp only [total, ih]
    grind

theorem quad (a b c : R) (u v w : ι → R) (D : List ι) :
    total (fun i => (a*u i+b*v i+c*w i)^2) D =
      a^2*total (fun i => (u i)^2) D + b^2*total (fun i => (v i)^2) D +
      c^2*total (fun i => (w i)^2) D + 2*a*b*total (fun i => u i*v i) D +
      2*a*c*total (fun i => u i*w i) D + 2*b*c*total (fun i => v i*w i) D := by
  induction D with
  | nil => simp only [total]; grind
  | cons i is ih =>
    simp only [total, ih]
    grind

def three (u v w : ι → R) (D : List ι) (x y : R) : Prop :=
    total u D = -x ∧ total v D = -y ∧ total w D = -x-y ∧
    total (fun i => (u i)^2) D = -x^2 ∧
    total (fun i => (v i)^2) D = -y^2 ∧
    total (fun i => (w i)^2) D = -x^2-y^2 ∧
    total (fun i => u i*v i) D = -x*y ∧
    total (fun i => u i*w i) D = -x^2 ∧
    total (fun i => v i*w i) D = -y^2

def combo (a b c : R) (u v w : ι → R) (i : ι) := a*u i+b*v i+c*w i

theorem known (a b c x y : R) (u v w : ι → R) (D : List ι)
    (h : three u v w D x y) :
    total (combo a b c u v w) D = first a b c x y ∧
    total (fun i => (combo a b c u v w i)^2) D = second a b c x y := by
  obtain ⟨L,M,N,P,Q,S,A,B,C⟩ := h
  unfold combo first second
  rw [lin, quad, L, M, N, P, Q, S, A, B, C]
  grind

def count (R : Type) [Lean.Grind.CommRing R] (D : List ι) := total (fun _ => (1:R)) D

theorem pair_row (t : R) (u : ι → R) (D : List ι) :
    total (fun j => (t-u j)^2-(t-u j)) D =
      (t^2-t)*count R D+(1-2*t)*total u D + total (fun j => (u j)^2) D := by
  unfold count
  induction D with
  | nil => simp only [total]; grind
  | cons i is ih =>
    simp only [total, ih]
    grind

theorem pair_matrix (u : ι → R) (D D' : List ι) :
    total (fun i => total (fun j => (u i-u j)^2-(u i-u j)) D') D =
      (total (fun i => (u i)^2) D - total u D)*count R D' +
      (count R D - 2*total u D)*total u D' + count R D*total (fun i => (u i)^2) D' := by
  induction D with
  | nil => simp only [count, total]; grind
  | cons i is ih =>
    have r := pair_row (u i) u D'
    unfold count at *
    simp only [total, ih, r]
    grind

def doubled (u : ι → R) (D : List ι) :=
    total (fun i => total (fun j => (u i-u j)^2-(u i-u j)) D) D

theorem trace_coeff (a b c x y : R) (u v w : ι → R) (D : List ι)
    (h : three u v w D x y) (hc : count R D = -2) :
    doubled (combo a b c u v w) D = 2*form a b c x y := by
  obtain ⟨h1,h2⟩ := known a b c x y u v w D h
  unfold doubled
  rw [pair_matrix, hc, h1, h2, ← moments]
  grind

end BranchMoment
