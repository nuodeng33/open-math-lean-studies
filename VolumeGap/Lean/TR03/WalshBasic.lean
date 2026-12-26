module

public import TR03.Arrangement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! Real Walsh rotations with an ordered agreement estimate. -/
@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TR03
open Finset

/-- On every pair of positions of a group, a total mass at least a is
carried by contrasts whose two signs agree. Equal positions are allowed. -/
def Flat.PairFloor {γ κ ν : Type*} [Fintype γ] [DecidableEq γ] {z : γ}
    (W : Flat z) (l : Space γ κ ν → ℝ) (a : ℝ) : Prop :=
  ∀ (g : κ) (u v : γ), a ≤
    ∑ r ∈ univ.erase z, if W.entry r u = W.entry r v then l (.inl (r,g)) else 0

namespace Walsh
variable {s : ℕ} [NeZero s]

def pair (i : Fin s) (a : Fin 2) : Fin (s*2) := finProdFinEquiv (i,a)

theorem pair_zero : pair (0 : Fin s) 0 = 0 := by
  apply Fin.ext
  rw [pair,finProdFinEquiv_apply_val]
  simp

omit [NeZero s] in
theorem block_sum (f : Fin (s*2) → ℝ) :
    ∑ x, f x = ∑ i : Fin s, (f (pair i 0) + f (pair i 1)) := by
  rw [← Equiv.sum_comp (finProdFinEquiv (m := s) (n := 2)) f,Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two,pair]

omit [NeZero s] in
theorem pair_le {i j : Fin s} (h : i ≤ j) (a : Fin 2) : pair i a ≤ pair j a := by
  change i.val ≤ j.val at h
  change a.val + 2*i.val ≤ a.val + 2*j.val
  omega

def signed (x : ℝ) (a b : Fin 2) := if a = 0 ∨ b = 0 then x else -x

theorem pair_inner (x y : ℝ) (a b : Fin 2) :
    signed x 0 a * signed y 0 b + signed x 1 a * signed y 1 b =
      if a = b then 2*(x*y) else 0 := by
  fin_cases a <;> fin_cases b <;> norm_num [signed] <;> ring

def stepEntry (W : Flat (0 : Fin s)) (i j : Fin (s*2)) : ℝ :=
  let x := finProdFinEquiv.symm i
  let y := finProdFinEquiv.symm j
  signed (W.entry x.1 y.1) x.2 y.2

theorem pair_step (W : Flat (0 : Fin s)) (i j : Fin s) (a b : Fin 2) :
    stepEntry W (pair i a) (pair j b) = signed (W.entry i j) a b := by
  simp only [stepEntry,pair,Equiv.symm_apply_apply]

omit [NeZero s] in
theorem pair_surj (x : Fin (s*2)) : ∃ (i : Fin s) (a : Fin 2), pair i a = x := by
  obtain ⟨⟨i,a⟩,he⟩ := (finProdFinEquiv (m := s) (n := 2)).surjective x
  exact ⟨i,a,he⟩

def double (W : Flat (0 : Fin s)) : Flat (0 : Fin (s*2)) where
  entry := stepEntry W
  square := by
    intro i j
    obtain ⟨i,a,rfl⟩ := pair_surj i
    obtain ⟨j,b,rfl⟩ := pair_surj j
    rw [pair_step]
    unfold signed
    split <;> simp only [neg_mul_neg,W.square]
  top := by
    intro j
    obtain ⟨j,b,rfl⟩ := pair_surj j
    rw [← pair_zero,pair_step]
    simp [signed,W.top]
  columns := by
    intro i j
    obtain ⟨i,a,rfl⟩ := pair_surj i
    obtain ⟨j,b,rfl⟩ := pair_surj j
    rw [block_sum]
    simp only [pair_step,pair_inner]
    simp only [pair,EmbeddingLike.apply_eq_iff_eq,Prod.mk.injEq]
    by_cases h : a = b
    · simp only [h,↓reduceIte,and_true,← mul_sum,W.columns,Fintype.card_fin,Nat.cast_mul,
        Nat.cast_ofNat]
      split <;> ring
    simp [h]

end Walsh
end TR03
