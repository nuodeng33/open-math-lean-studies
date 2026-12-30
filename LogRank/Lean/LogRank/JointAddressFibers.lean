module

public import LogRank.JointAddressPhase

/-! A rectangle of relative side size at least 2⁻ᵇ has many fibers of relative size at least 2⁻⁽ᵇ⁺¹⁾. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointAddress

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairBlock Angle SlotMove SlotMenu SlotMix PairLaw
variable {D L M T : Type} {s g ℓ : ℕ} {t ε : ℝ}

variable [Fintype X] [Fintype Y]

def sectionAt (R : Finset (X × Y)) (x : X) : Finset Y := univ.filter fun y => (x,y) ∈ R

def large (R : Finset (X × Y)) (b : ℕ) :=
  univ.filter fun x => Fintype.card Y ≤ 2^b * (sectionAt R x).card

theorem size_sum (R : Finset (X × Y)) : ∑ x, (sectionAt R x).card = R.card := by
  have h : univ.filter (fun p : X × Y => p ∈ R) = R := by ext; simp
  simp only [sectionAt,card_filter]
  simpa only [card_filter,Fintype.sum_prod_type] using congrArg Finset.card h

theorem retain [Nonempty Y] {R : Finset (X × Y)}
    (h : Fintype.card (X × Y) ≤ 2^b * R.card) :
    Fintype.card X ≤ 2^(b+1) * (large R (b+1)).card := by
  let N := Fintype.card Y
  let c := 2^(b+1)
  let S := large R (b+1)
  have hl (x : X) :
      c * (sectionAt R x).card ≤ N + (if x ∈ S then c*N else 0) := by
    by_cases hx : x ∈ S
    · rw [ite_eq_left hx]
      exact (Nat.mul_le_mul_left c (card_le_univ _)).trans (Nat.le_add_left _ _)
    have hh : ¬ N ≤ c*(sectionAt R x).card :=
      fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩)
    rw [ite_eq_right hx,Nat.add_zero]
    exact (lt_of_not_ge hh).le
  have hs := sum_le_sum (s := univ) (fun x _ => hl x)
  rw [← Finset.mul_sum,size_sum,sum_add_distrib,sum_const,card_univ,
    ← sum_filter,show (univ.filter fun x => x ∈ S) = S by ext; simp,
    sum_const,smul_eq_mul,smul_eq_mul] at hs
  have hh : 2*(Fintype.card X*N) ≤ c*R.card := by
    rw [Fintype.card_prod] at h
    rw [show c = 2*2^b by exact pow_succ' _ _,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ h
  have h₀ : Fintype.card X*N ≤ S.card*(c*N) := by omega
  rw [← mul_assoc,mul_comm S.card] at h₀
  exact Nat.le_of_mul_le_mul_right h₀ Fintype.card_pos

end LogRank.JointAddress
