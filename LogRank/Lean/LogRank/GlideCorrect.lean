module

public import LogRank.GlidePin

/-! The gap between distinct Boolean members of the affine span
corrects errors even when they depend on the whole proposed representation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Glide

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Echo Braid
variable {X Y Z I : Type} {f : X → Y → Bool} {a b d h k m n r s t : ℕ}
variable {W : Submodule ℝ (Y → ℝ)} {v w : Y → ℝ} {g : Y → Bool} {δ : ℝ}
variable {l : Fin t → X} {c : (Fin t → Bool) → ℝ}

open Literals

def affine (f : X → Y → Bool) (g : Y → Bool) := (fun y => bit (g y)) ∈ forms f 1

theorem row (f : X → Y → Bool) (x : X) : affine f (f x) := letter f x

theorem complement (f : X → Y → Bool) (x : X) : affine f (fun y => !(f x y)) := by
  have he : (fun y => bit (!(f x y))) = (fun _ : Y => (1:ℝ)) - (bitMatrix f).row x := by
    ext y
    cases hs : f x y <;> simp [bit,hs]
  unfold affine
  rw [he]
  exact (forms f 1).sub_mem (constant f _) (letter f x)

variable [Fintype Y]

def diff (g g' : Y → Bool) := univ.filter fun y => g y ≠ g' y

def Close (r : ℕ) (g z : Y → Bool) :=
  thin r*(diff g z).card < 8*Fintype.card Y

theorem triangle (g h z : Y → Bool) : (diff g h).card ≤ (diff g z).card+(diff h z).card := by
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  intro y hy
  simp only [diff,mem_union,mem_filter,mem_univ,true_and] at hy ⊢
  exact or_iff_not_imp_left.mpr fun hz he => hy ((not_not.mp hz).trans he.symm)

variable [Fintype X]

theorem unique (hc : Stable f 1 a) (ha : 0 < a) (hr : 64 ≤ (bitMatrix f).rank)
    {h z : Y → Bool} (hg : affine f g) (hh : affine f h)
    (h₀ : Close (bitMatrix f).rank g z) (h₁ : Close (bitMatrix f).rank h z) : g = h := by
  by_contra hn
  let u y := bit (g y)-bit (h y)
  have hu : u ∈ forms f 1 := (forms f 1).sub_mem hg hh
  have hu' : u ≠ 0 := by
    intro he
    apply hn
    exact funext fun y => bit_inj (sub_eq_zero.mp (congrFun he y))
  have hm := content hc ha hu hu'
  have he : locus u = diff g h := by
    ext y
    simp [locus,diff,u,sub_eq_zero,bit_inj.eq_iff]
  rw [he,pow_one] at hm
  let r := (bitMatrix f).rank
  have hs : 16*(r+1) ≤ thin r := by
    have : 64 ≤ r := hr
    unfold thin
    nlinarith
  have ht := Nat.mul_le_mul_left (thin r) (triangle g h z)
  rw [mul_add] at ht
  have hu₀ := (Nat.mul_le_mul_left 16 hm).trans
    (by rw [← mul_assoc];exact Nat.mul_le_mul_right _ hs :
      16*((r+1)*(diff g h).card) ≤ thin r*(diff g h).card)
  unfold Close at h₀ h₁
  unfold r at *
  omega

theorem correct (hc : Stable f 1 a) (ha : 0 < a) (hr : 64 ≤ (bitMatrix f).rank)
    {z : Y → Bool} (hg : affine f g) (hz : affine f z)
    (h : Close (bitMatrix f).rank g z) : g = z := by
  let _ := hc.right
  exact unique hc ha hr hg hz h (by
    have := Fintype.card_pos (α:=Y)
    simp [Close,diff,this])

end LogRank.Glide
