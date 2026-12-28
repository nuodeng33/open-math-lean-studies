import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Ideal.Quotient.Operations

open TrivSqZeroExt
open scoped BigOperators
set_option autoImplicit false

/-!
# Minimum size of a multiplicative test retaining independent mixed coefficients

This file concerns only commutative algebra. It makes no assumptions about
the origin of the equations. No Hodge-theoretic or analytic claims are made.
-/

namespace MixedTest

variable {K B : Type} [Field K] [CommRing B] [Algebra K B]

/-- Multiplication by a square-zero element allows two independent layers
as soon as the higher one is independent. -/
lemma twoLayers {ι : Type} [Fintype ι] (u : B) (v : ι → B)
    (hu : u * u = 0) (h : LinearIndependent K (fun j => u * v j)) :
    LinearIndependent K (fun p : Bool × ι => if p.1 then u * v p.2 else v p.2) := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro g hg
  rw [Fintype.sum_prod_type, Fintype.sum_bool] at hg
  simp only [Bool.false_eq_true, ite_true, ite_false] at hg
  have h0 : ∀ j, g (false, j) = 0 := by
    apply h (fun j => g (false, j))
    have t := congrArg (fun x => u * x) hg
    simpa only [mul_add, Finset.mul_sum, mul_smul_comm, ← mul_assoc, hu, zero_mul,
      smul_zero, Finset.sum_const_zero, zero_add, mul_zero] using t
  have h1 : ∀ j, g (true, j) = 0 := by
    apply h (fun j => g (true, j))
    simpa only [h0, zero_smul, Finset.sum_const_zero, add_zero] using hg
  rintro ⟨_ | _, j⟩
  · exact h0 j
  · exact h1 j

/-- The indices of the independent family can be arbitrary. No locality
or grading assumptions on the test algebra are needed for the lower bound. -/
theorem mixed_lower [Module.Finite K B] {n : ℕ} {ι : Type} [Fintype ι]
    (u : Fin n → B) (v : ι → B) (sq : ∀ i, u i * u i = 0)
    (h : LinearIndependent K (fun j => (∏ i, u i) * v j)) :
    2 ^ n * Fintype.card ι ≤ Module.finrank K B := by
  induction n generalizing ι with
  | zero => simpa using h.fintype_card_le_finrank
  | succ n ih =>
    let y : Fin n → B := fun i => u i.succ
    let a := ∏ i, y i
    let w : Bool × ι → B := fun p => if p.1 then u 0 * v p.2 else v p.2
    have e : (∏ i, u i) = u 0 * a := Fin.prod_univ_succ _
    have h' : LinearIndependent K (fun j => u 0 * (a * v j)) := by
      simpa only [e, mul_assoc] using h
    have hd := twoLayers (u 0) (fun j => a * v j) (sq 0) h'
    have he : (fun p => a * w p) =
        (fun p : Bool × ι => if p.1 then u 0 * (a * v p.2) else a * v p.2) := by
      funext p
      rcases p with ⟨_ | _, j⟩
      · rfl
      · exact mul_left_comm a (u 0) (v j)
    rw [← he] at hd
    have t := ih y w (fun i => sq i.succ) hd
    simpa only [Fintype.card_prod, Fintype.card_bool, Nat.pow_succ, Nat.mul_assoc] using t

theorem nonzero_product_lower [Module.Finite K B] {n : ℕ}
    (u : Fin n → B) (sq : ∀ i, u i * u i = 0) (h : (∏ i, u i) ≠ 0) :
    2 ^ n ≤ Module.finrank K B := by
  have li : LinearIndependent K (fun _ : Unit => (∏ i, u i) * (1 : B)) := by
    simpa only [linearIndependent_unique_iff, mul_one] using h
  simpa using mixed_lower u (fun _ : Unit => (1 : B)) sq li

/-- A test that can read m independent coefficients through a common product of n
square-zero elements, with coefficients encoded as successive powers of z. -/
def Reads (K B : Type) [Field K] [CommRing B] [Algebra K B] (n m : ℕ) : Prop :=
  ∃ (u : Fin n → B) (z : B), (∀ i, u i * u i = 0) ∧
    LinearIndependent K (fun j : Fin m => (∏ i, u i) * z ^ j.val)

/-- Set of attainable test dimensions. -/
def sizes (K : Type) [Field K] (n m : ℕ) : Set ℕ :=
  {d | ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B),
    Module.Finite K B ∧ Module.finrank K B = d ∧ Reads K B n m}

private lemma double_read {n m : ℕ} (h : Reads K B n m) :
    Reads K (TrivSqZeroExt B B) (n+1) m := by
  obtain ⟨u, z, sq, li⟩ := h
  let μ := inlAlgHom K B B
  let v : Fin (n+1) → TrivSqZeroExt B B :=
    Fin.cases (inr 1) (fun i => μ (u i))
  refine ⟨v, μ z, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact inr_mul_inr (R := B) (1 : B) (1 : B)
    · change μ (u j) * μ (u j) = 0
      rw [← map_mul, sq, map_zero]
  · let f := (inrHom B B).restrictScalars K
    have fi : Function.Injective f := inr_injective
    have hli := li.map' f (LinearMap.ker_eq_bot.mpr fi)
    have e : (fun j : Fin m => (∏ i, v i) * μ z ^ j.val) =
        f ∘ (fun j : Fin m => (∏ i, u i) * z ^ j.val) := by
      funext j
      rw [Fin.prod_univ_succ]
      change (inr 1 : TrivSqZeroExt B B) * (∏ i, μ (u i)) * μ z ^ j.val =
        inr ((∏ i, u i) * z ^ j.val)
      rw [mul_assoc, ← map_pow, ← map_prod, ← map_mul, mul_comm]
      change (inl _ : TrivSqZeroExt B B) * inr 1 = _
      rw [inl_mul_inr, smul_eq_mul, mul_one]
    rw [e]
    exact hli

open Polynomial

private lemma oneVariable (K : Type) [Field K] (m : ℕ) :
    m ∈ sizes K 0 m := by
  let p : K[X] := X ^ m
  have hp : p ≠ 0 := (monic_X_pow m).ne_zero
  let pb := AdjoinRoot.powerBasis hp
  have hdim : pb.dim = m := (AdjoinRoot.powerBasis_dim hp).trans (natDegree_X_pow m)
  refine ⟨AdjoinRoot p, inferInstance, inferInstance, pb.finite, pb.finrank.trans hdim,
    Fin.elim0, pb.gen, (fun i => i.elim0), ?_⟩
  have h : LinearIndependent K (fun j : Fin pb.dim => pb.gen ^ j.val) := by
    simpa only [← pb.basis_eq_pow] using pb.basis.linearIndependent
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  rw [← hdim]
  exact h

/-- Adjoin a dual number at each step. -/
theorem mixed_upper (K : Type) [Field K] (n m : ℕ) : 2 ^ n * m ∈ sizes K n m := by
  induction n with
  | zero =>
    simpa using oneVariable K m
  | succ n ih =>
    obtain ⟨B, cr, alg, fin, dim, rd⟩ := ih
    refine ⟨TrivSqZeroExt B B, inferInstance, inferInstance, ?_, ?_, double_read rd⟩
    · exact inferInstanceAs (Module.Finite K (B × B))
    · change Module.finrank K (B × B) = _
      rw [Module.finrank_prod, dim, Nat.pow_succ, Nat.mul_comm (2^n) 2, Nat.mul_assoc, Nat.two_mul]

theorem exact_cost (K : Type) [Field K] (n m : ℕ) :
    IsLeast (sizes K n m) (2 ^ n * m) := by
  refine ⟨mixed_upper K n m, ?_⟩
  rintro d ⟨A, cr, alg, fin, dim, u, z, sq, li⟩
  rw [← dim]
  simpa using (mixed_lower u (fun j : Fin m => z ^ j.val) sq li)

theorem book_seven (K : Type) [Field K] : IsLeast (sizes K 2 7) 28 :=
  exact_cost K 2 7

/-- A split residue map whose kernel is precisely the nonunits.
This certifies locality and residue field K without choosing coordinates. -/
def SplitLocal (K B : Type) [Field K] [CommRing B] [Algebra K B] : Prop :=
  ∃ p : B →ₐ[K] K, ∀ b, IsUnit b ↔ p b ≠ 0

def localSizes (K : Type) [Field K] (n : ℕ) : Set ℕ :=
  {d | ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B),
    Module.Finite K B ∧ Module.finrank K B = d ∧ SplitLocal K B ∧
    ∃ u : Fin n → B, (∀ i, u i * u i = 0) ∧ (∏ i, u i) ≠ 0}

private lemma local_upper (K : Type) [Field K] (n : ℕ) : 2 ^ n ∈ localSizes K n := by
  induction n with
  | zero =>
    refine ⟨K, inferInstance, inferInstance, inferInstance, ?_, ?_, Fin.elim0,
      (fun i => i.elim0), ?_⟩
    · rw [Module.finrank_self, pow_zero]
    · exact ⟨AlgHom.id K K, fun _ => isUnit_iff_ne_zero⟩
    · simp
  | succ n ih =>
    obtain ⟨A, cr, alg, fin, dim, ⟨p, hp⟩, u, sq, nz⟩ := ih
    let μ := inlAlgHom K A A
    let v : Fin (n+1) → TrivSqZeroExt A A :=
      Fin.cases (inr 1) (fun i => μ (u i))
    refine ⟨TrivSqZeroExt A A, inferInstance, inferInstance, ?_, ?_, ?_, v, ?_, ?_⟩
    · exact inferInstanceAs (Module.Finite K (A × A))
    · change Module.finrank K (A × A) = _
      rw [Module.finrank_prod, dim, Nat.pow_succ, Nat.mul_two]
    · refine ⟨p.comp (fstHom K A A), fun x => ?_⟩
      rw [isUnit_iff_isUnit_fst, hp]
      rfl
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact inr_mul_inr (R := A) (1 : A) (1 : A)
      · change μ (u j) * μ (u j) = 0
        rw [← map_mul, sq, map_zero]
    · rw [Fin.prod_univ_succ]
      change (inr 1 : TrivSqZeroExt A A) * (∏ i, μ (u i)) ≠ 0
      rw [← map_prod, mul_comm]
      change (inl _ : TrivSqZeroExt A A) * inr 1 ≠ 0
      rw [inl_mul_inr, smul_eq_mul, mul_one, ← inr_zero A]
      exact inr_injective.ne nz

theorem local_exact (K : Type) [Field K] (n : ℕ) :
    IsLeast (localSizes K n) (2 ^ n) := by
  refine ⟨local_upper K n, ?_⟩
  rintro d ⟨A, cr, alg, fin, dim, _, u, sq, nz⟩
  rw [← dim]
  exact nonzero_product_lower u sq nz

open MvPowerSeries

/-- Truncation by weighted total order. All weights equal to one gives
ordinary truncation at total degree strictly less than N. -/
def cut (K : Type) [Field K] {σ : Type} (w : σ → ℕ) (N : ℕ) :
    Ideal (MvPowerSeries σ K) where
  carrier := {f | N ≤ f.weightedOrder w}
  zero_mem' := by simp
  add_mem' := fun ha hb => (le_min ha hb).trans (min_weightedOrder_le_add w)
  smul_mem' r f hf := by
    change (N : ℕ∞) ≤ weightedOrder w (r * f)
    rw [weightedOrder_mul]
    exact le_add_left hf

/-- In every weighted total-order test, square-zero inputs kill one another. -/
theorem cut_blind (K : Type) [Field K] {σ : Type} (w : σ → ℕ) (N : ℕ)
    (x y : MvPowerSeries σ K ⧸ cut K w N) (hx : x * x = 0) (hy : y * y = 0) :
    x * y = 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hx hy ⊢
  change (N : ℕ∞) ≤ weightedOrder w (f * f) at hx
  change (N : ℕ∞) ≤ weightedOrder w (g * g) at hy
  change (N : ℕ∞) ≤ weightedOrder w (f * g)
  rw [weightedOrder_mul] at hx hy ⊢
  rcases le_total (weightedOrder w f) (weightedOrder w g) with h | h
  · exact hx.trans (add_le_add_right h _)
  · exact hy.trans (add_le_add_left h _)

theorem cut_blind_many (K : Type) [Field K] {σ : Type} (w : σ → ℕ) (N n : ℕ)
    (u : Fin (n+2) → MvPowerSeries σ K ⧸ cut K w N) (hu : ∀ i, u i * u i = 0) :
    ∏ i, u i = 0 := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, ← mul_assoc,
    cut_blind K w N _ _ (hu _) (hu _), zero_mul]

end MixedTest
