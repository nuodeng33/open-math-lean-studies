module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic

/-! Real nonnegative factorizations, with no restrictions on the
ranks of the two factors, supports, or symmetries. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real
namespace RankCompetition.NR01

variable {I J : Type*} {r : ℕ} {A : I → J → ℝ}

def Factors (A : I → J → ℝ) (r : ℕ) : Prop :=
  ∃ (u : I → Fin r → ℝ) (v : Fin r → J → ℝ),
    (∀ i k, 0 ≤ u i k) ∧ (∀ k j, 0 ≤ v k j) ∧
    ∀ i j, A i j = ∑ k, u i k * v k j

def theta (n : ℕ) : ℝ := π / n

def entry (n x y : ℕ) : ℝ :=
  cos (theta n) - cos (((x : ℝ) - y) * theta n)

def slack (n : ℕ) (i j : Fin n) : ℝ :=
  entry n (2*i.val+1) (2*j.val)

theorem slack_eq (n : ℕ) (i j : Fin n) :
    slack n i j = cos (π/n) - cos ((2*(i.val:ℝ)+1-2*j.val)*π/n) := by
  unfold slack entry theta
  push_cast
  rw [mul_div_assoc]

def prediction (n : ℕ) : ℕ :=
  let k := Nat.clog 2 n
  if n ≤ 2^(k-1)+2^(k-2) then 2*k-1 else 2*k

def Exact (n r : ℕ) : Prop := IsLeast {s | Factors (slack n) s} r

def Target : Prop := ∀ n : ℕ, 3 ≤ n → Exact n (prediction n)

theorem Factors.nonneg (h : Factors A r) (i : I) (j : J) : 0 ≤ A i j := by
  obtain ⟨u, v, hu, hv, he⟩ := h
  rw [he]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hu i k) (hv k j)

theorem Factors.prepend {B : I → J → ℝ} (h : Factors B r) (x : I → ℝ) (y : J → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (he : ∀ i j, A i j = x i * y j + B i j) : Factors A (r+1) := by
  obtain ⟨u, v, hu, hv, hB⟩ := h
  refine ⟨fun i => Fin.cons (x i) (u i), Fin.cons y v, ?_, ?_, ?_⟩
  · intro i k
    cases k using Fin.cases
    · exact hx i
    · exact hu i _
  · intro k j
    cases k using Fin.cases
    · exact hy j
    · exact hv _ j
  · intro i j
    simp [Fin.sum_univ_succ, he, hB]

theorem Factors.pad {s : ℕ} (h : Factors A r) (hs : r ≤ s) : Factors A s := by
  induction hs with
  | refl => exact h
  | step _ ih =>
    exact ih.prepend (fun _ => 0) (fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl) (by simp)

theorem empty_factors (h : ∀ i j, A i j = 0) : Factors A 0 :=
  ⟨0, 0, fun _ _ => le_rfl, fun _ _ => le_rfl, by simp [h]⟩

theorem positive_step {n : ℕ} (hn : 0 < n) : 0 < theta n := by
  unfold theta
  positivity

theorem full_turn {n : ℕ} (hn : 0 < n) : (n:ℝ) * theta n = π := by
  unfold theta
  field_simp

end RankCompetition.NR01
