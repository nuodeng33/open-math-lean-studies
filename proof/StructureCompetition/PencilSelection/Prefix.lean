module

public import StructureCompetition.PencilSelection.Program
public import Mathlib.Tactic.ComputeDegree

/-!
# The centered four-product prefix

PENCIL-SELECTION.md §1, PENCIL-44.md §1. No nonvanishing
condition is required for the first four genuine products.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module
open scoped Polynomial
noncomputable section

structure Prefix where
  d : ℝ
  e : ℝ
  h6 : ℝ
  h5 : ℝ
  h4 : ℝ
  h3 : ℝ
  h2 : ℝ
  h1 : ℝ

def quartic (a b : ℝ) : ℝ[X] := X^4 + (C a * X^2 + C b * X)
def Prefix.L (P : Prefix) := quartic P.d P.e
def Prefix.H (P : Prefix) : ℝ[X] :=
  X^8 + (C P.h6 * X^6 + C P.h5 * X^5 + C P.h4 * X^4 +
    C P.h3 * X^3 + C P.h2 * X^2 + C P.h1 * X)
def Prefix.T (P : Prefix) := P.H * P.L

abbrev first : Reg := augment initial (X^2)
abbrev early : Reg := augment first (X^4)
abbrev Prefix.U (P : Prefix) : Reg := augment early P.H
abbrev Prefix.V (P : Prefix) : Reg := augment P.U P.T
abbrev Prefix.plane (P : Prefix) (F G : ℝ[X]) : Reg := augment (augment P.V G) F

variable (P : Prefix)

lemma initial_one : (1 : ℝ[X]) ∈ initial := old_mem (mem_span_singleton_self _)
lemma initial_X : (X : ℝ[X]) ∈ initial := new_mem _ _
lemma early_one : (1 : ℝ[X]) ∈ early := old_mem (old_mem initial_one)
lemma early_X : (X : ℝ[X]) ∈ early := old_mem (old_mem initial_X)
lemma early_X2 : (X^2 : ℝ[X]) ∈ early := old_mem (new_mem _ _)
lemma early_X4 : (X^4 : ℝ[X]) ∈ early := new_mem _ _

lemma mul_C_mem {V : Reg} {f : ℝ[X]} (a : ℝ) (h : f ∈ V) : C a * f ∈ V := by
  rw [← smul_eq_C_mul]
  exact V.smul_mem a h

lemma quartic_mem (a b : ℝ) : quartic a b ∈ early :=
  early.add_mem early_X4 (early.add_mem (mul_C_mem _ early_X2) (mul_C_mem _ early_X))

lemma early_le_U : early ≤ P.U := le_sup_left
lemma U_le_V : P.U ≤ P.V := le_sup_left
lemma early_le_V : early ≤ P.V := (early_le_U P).trans (U_le_V P)
lemma V_le_plane (F G : ℝ[X]) : P.V ≤ P.plane F G := le_sup_left.trans le_sup_left

lemma L_mem : P.L ∈ early := quartic_mem _ _
lemma H_mem : P.H ∈ P.U := new_mem _ _
lemma T_mem : P.T ∈ P.V := new_mem _ _

theorem program_first : Program initial 1 first := by
  rw [first,pow_two]
  exact Program.start.gate initial_X initial_X

theorem program_early : Program initial 2 early := by
  have h : (X^2 : ℝ[X]) ∈ first := new_mem _ _
  rw [early,show (X^4 : ℝ[X]) = X^2 * X^2 by ring]
  exact program_first.gate h h

/-- Two quartics realize the prescribed octic up to an old readout.
Their quadratic coefficients differ by one, so the two linear
coefficients can match the quintic and cubic rows independently. -/
theorem octic_product : ∃ f ∈ early, ∃ g ∈ early, P.H - f*g ∈ early := by
  let a := (P.h6 - 1)/2
  let c := P.h3 - a*P.h5
  let b := P.h5 - c
  have h6 : P.h6 = a+1+a := by unfold a; ring
  have h5 : P.h5 = b+c := by unfold b; ring
  have h3 : P.h3 = a*b+(a+1)*c := by unfold b c; ring
  refine ⟨quartic (a+1) b,quartic_mem _ _,quartic a c,quartic_mem _ _,?_⟩
  have he : P.H - quartic (a+1) b * quartic a c =
      C (P.h4 - (a+1)*a) * X^4 + C (P.h2 - b*c) * X^2 + C P.h1 * X := by
    unfold Prefix.H quartic
    rw [h6,h5,h3]
    simp only [map_add,map_sub,map_mul,map_one]
    ring
  rw [he]
  exact early.add_mem (early.add_mem (mul_C_mem _ early_X4)
    (mul_C_mem _ early_X2)) (mul_C_mem _ early_X)

theorem program_U : Program initial 3 P.U := by
  obtain ⟨f,hf,g,hg,h⟩ := octic_product P
  rw [Prefix.U,augment_eq h]
  exact program_early.gate hf hg

theorem program_V : Program initial 4 P.V :=
  (program_U P).gate (H_mem P) (early_le_U P (L_mem P))

theorem degree_L : P.L.natDegree = 4 := by
  unfold Prefix.L quartic
  compute_degree!

theorem degree_H : P.H.natDegree = 8 := by
  unfold Prefix.H
  compute_degree!

theorem monic_L : P.L.Monic := by
  unfold Prefix.L quartic
  apply (monic_X_pow _).add_of_left
  apply degree_lt_degree
  rw [natDegree_X_pow]
  compute_degree!

theorem monic_H : P.H.Monic := by
  unfold Prefix.H
  apply (monic_X_pow _).add_of_left
  apply degree_lt_degree
  rw [natDegree_X_pow]
  compute_degree!

theorem monic_T : P.T.Monic := (monic_H P).mul (monic_L P)

theorem degree_T : P.T.natDegree = 12 := by
  rw [Prefix.T,(monic_H P).natDegree_mul (monic_L P),degree_H,degree_L]

theorem bounded_U : bounded P.U 8 := program_degree (program_U P)

theorem bounded_V : bounded P.V 12 :=
  bounded_augment (bounded_mono (bounded_U P) (by decide)) (degree_T P).le

lemma above_bound {V : Reg} {p : ℝ[X]} {n : ℕ} (h : bounded V n)
    (hp : n < p.natDegree) : p ∉ V := fun he => (h _ he).not_gt hp

theorem rank_early : finrank ℝ early = 4 := by
  have hx : (X^2 : ℝ[X]) ∉ initial := above_bound bounded_initial (by simp)
  have hy : (X^4 : ℝ[X]) ∉ first := above_bound (program_degree program_first) (by simp)
  rw [early,rank_augment hy,first,rank_augment hx,rank_initial]

theorem rank_U : finrank ℝ P.U = 5 := by
  have h : P.H ∉ early := above_bound (program_degree program_early) (by rw [degree_H]; decide)
  rw [Prefix.U,rank_augment h,rank_early]

theorem rank_V : finrank ℝ P.V = 6 := by
  have h : P.T ∉ P.U := above_bound (bounded_U P) (by rw [degree_T]; decide)
  rw [Prefix.V,rank_augment h,rank_U]

theorem rank_plane {F G : ℝ[X]} (hf : F.natDegree = 24) (hg : G.natDegree = 20) :
    finrank ℝ (P.plane F G) = 8 := by
  have hy : G ∉ P.V := above_bound (bounded_V P) (by rw [hg]; decide)
  have hb : bounded (augment P.V G) 20 :=
    bounded_augment (bounded_mono (bounded_V P) (by decide)) hg.le
  have hx : F ∉ augment P.V G := above_bound hb (by rw [hf]; decide)
  rw [Prefix.plane,rank_augment hx,rank_augment hy,rank_V]

end
end StructureCompetition.PencilSelection
