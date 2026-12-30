module

public import LogRank.DyadCoincide
public import LogRank.DyadFamily
public import Mathlib.Data.ZMod.Basic

/-! Independent coordinates can be spliced across two copies without
changing their joint law. Coefficients are binary, including the empty list. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Dyad

open Finset Real Spread
open scoped Classical

variable {A B C D G I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype G] [Fintype I]

variable {m : ℕ}

abbrev Mask (m : ℕ) := Fin m → ZMod 2

def draws (p : Fin m → Law G) : Law (Fin m → G) :=
  ⟨fun x => ∏ i, (p i).val (x i),fun _ => prod_nonneg fun _ _ => nn _ _,by
    rw [← Fintype.prod_sum (fun i => (p i).val)]
    simp only [total,prod_const_one]⟩

def splice (c : Mask m) (x y : Fin m → G) : Fin m → G :=
  fun i => if c i = 0 then y i else x i

def switch (G : Type) (c : Mask m) :
    ((Fin m → G) × (Fin m → G)) ≃ ((Fin m → G) × (Fin m → G)) where
  toFun z := (splice c z.1 z.2,splice c z.2 z.1)
  invFun z := (splice c z.1 z.2,splice c z.2 z.1)
  left_inv z := by
    apply Prod.ext <;> funext i <;> by_cases h : c i = 0 <;> simp [splice,h]
  right_inv z := by
    apply Prod.ext <;> funext i <;> by_cases h : c i = 0 <;> simp [splice,h]

theorem switch_prob (p : Fin m → Law G) (c : Mask m)
    (z : (Fin m → G) × (Fin m → G)) :
    (draws p).val (switch G c z).1 * (draws p).val (switch G c z).2 =
      (draws p).val z.1 * (draws p).val z.2 := by
  simp only [draws,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases h : c i = 0 <;> simp [switch,splice,h,mul_comm]

variable [AddCommGroup G]

def selectSum (c : Mask m) (x : Fin m → G) := ∑ i, if c i = 0 then 0 else x i

def otherSum (c : Mask m) (x : Fin m → G) := ∑ i, if c i = 0 then x i else 0

omit [Fintype G] in
theorem select_add (ht : Binary G) (m : ℕ) : LinearFamily (selectSum (m := m) (G := G)) := by
  intro c d x
  rw [selectSum,selectSum,selectSum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have h (u : ZMod 2) : u = 0 ∨ u = 1 := by revert u; decide
  rw [Pi.add_apply]
  rcases h (c i) with ha|ha <;> rcases h (d i) with hb|hb <;>
    simp [ha,hb,show (1:ZMod 2)+1=0 by decide,ht (x i)]

omit [Fintype G] in
theorem split_sum (c : Mask m) (x : Fin m → G) :
    selectSum c x + otherSum c x = ∑ i, x i := by
  rw [selectSum,otherSum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by split <;> simp

omit [Fintype G] in
theorem singleton_sum (x : Fin m → G) (i : Fin m) :
    selectSum (fun j => if j = i then 1 else 0) x = x i := by
  rw [selectSum,sum_eq_single_of_mem i (mem_univ _)]
  · simp
  intro j _ hj
  simp [hj]

end LogRank.Dyad
