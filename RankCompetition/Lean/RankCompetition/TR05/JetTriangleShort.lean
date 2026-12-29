module

public import RankCompetition.TR05.JetTriangleCases

/-!
The quotient in the dimension bound restricts short overhangs to four cases.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Triangle

variable {a b c h r q s x y u v m t z w k : ℕ}
variable (D : Sizes a b c q r x y s)
include D

theorem Sizes.bounds (hq : 240 ≤ q) (hx : x ≤ 6) (hy : 7*y ≤ q) :
    ∃ z, x+y+2=c+z ∧ z ≤ 3 := by
  have hc := D.pos
  have hw := D.phase_min
  have h₁ : x*y ≤ 6*y := Nat.mul_le_mul_right _ hx
  have h₂ : c ≤ x+y+2 := by
    by_contra! h
    have ht : q*(a+b+c-2) ≤ a*b := by
      apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < c)
      rw [mul_right_comm]
      apply le_trans _ D.budget
      exact Nat.mul_le_mul_right _ (by rw [D.sum,mul_comm];omega)
    rw [D.first,D.second,show 2*q+x+(2*q+y)+c-2 = 4*q+x+y+(c-2) by omega] at ht
    nlinarith only [ht,Nat.mul_le_mul_left q (show x+y+1 ≤ c-2 by omega),h₁,hy,hq]
  let z := x+y+2-c
  have hz : x+y+2=c+z := by unfold z;omega
  refine ⟨z,hz,?_⟩
  have hf := D.remainder_floor hz
  have he := D.xy
  by_contra! h
  have hh := Nat.mul_le_mul_left q (show 4 ≤ z by omega)
  have ht : 2*x+2*y ≤ x*y+4 := by
    have hv := Nat.mul_le_mul_left (x-2) (show 2 ≤ y by omega)
    have hm := congrArg (fun u => u*y) (show x-2+2=x by omega)
    have hn := congrArg (fun u => u*2) (show x-2+2=x by omega)
    nlinarith only [hv,hm,hn]
  omega

theorem Sizes.short (hq : 240 ≤ q) (hx : x ≤ 6) (hy : 7*y ≤ q) :
    ∃ z, x+y+2=c+z ∧ Pattern c x y q s z := by
  obtain ⟨z,hz,ht⟩ := D.bounds hq hx hy
  have hc := D.pos
  have hr := D.rem
  have hw := D.phase_min
  have hxy := D.xy
  have hf := D.remainder hz
  have hm : x*y ≤ 6*y := Nat.mul_le_mul_right _ hx
  have hq' : s+12 ≤ q := by omega
  have hu := (Nat.mul_le_mul_left s
    (show 4*q ≤ 4*q+x+y+(c-2) by omega)).trans hf
  refine ⟨z,hz,?_⟩
  rcases (show z=0 ∨ z=1 ∨ z=2 ∨ z=3 by omega) with rfl|rfl|rfl|rfl
  · simp only [mul_zero,zero_add] at hu
    apply small_0 hq' hxy
    · apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < q)
      nlinarith only [hu,Nat.mul_le_mul_left c (show x*y ≤ q by omega)]
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < q)
    nlinarith only [hu,Nat.mul_le_mul_right (x*y) (show 2*c ≤ q by omega)]
  · rw [mul_one] at hu
    apply small_1 hq' (by omega) hxy (by omega)
    · apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < q)
      nlinarith only [hu,Nat.mul_le_mul_left c (show x*y ≤ q by omega)]
    intro hh
    have hl := Nat.mul_le_mul_right y hh
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < q)
    nlinarith only [hu,Nat.mul_le_mul_left c (show 3*(x*y) ≤ q by omega)]
  · apply small_2 hq' (by omega) hxy (by omega)
    · apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 4*q+x+y+(c-2))
      have hl : 3*(q*2+x*y) ≤ 2*(4*q+x+y+(c-2)) := by omega
      nlinarith only [hf,Nat.mul_le_mul_left c hl]
    rintro (h|h)
    · apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 4*q+x+y+(c-2))
      have hl : 2*(q*2+x*y) ≤ 4*q+x+y+(c-2) := by rw [h,one_mul];omega
      nlinarith only [hf,Nat.mul_le_mul_left c hl]
    have hl := Nat.mul_le_mul (show c ≤ 11 by omega) (show x*y ≤ 36 by omega)
    by_contra! hh
    nlinarith only [hu,hl,Nat.mul_le_mul_right q (show c+1 ≤ 2*s by omega),hq]
  exact small_3 hq' (by omega) hxy (by omega) hr

end RankCompetition.TR05.Jet.Triangle
