module

public import LogRank.RigidRestrict
public import LogRank.RigidLinkBase

/-! A cumulative price from upper bounds on successive increments, with a separate first step. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rigid

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Layers Layers.Split
variable {X Y Z : Type} {r k d n m s L : ℕ} {f : X → Y → Bool}

theorem mass_succ {F : Finset (Finset (Fin n))} (d : ℕ) :
    mass F (d+1) = mass F d + layerCount F (d+1) := by
  have hm (j : ℕ) : mass F j = ∑ i ∈ range (j+1), layerCount F i := by
    simpa only [layerCount,mass,mem_range,Nat.lt_succ_iff] using
      (sum_card_fiberwise_eq_card_filter F (range (j+1)) Finset.card).symm
  rw [hm,hm,sum_range_succ]

theorem cumstep {F : Finset (Finset (Fin n))}
    (hbase : L+1 ≤ mass F 1)
    (h₁ : layerCount F 2 ≤ L.choose 2)
    (hh : ∀ j, 2 ≤ j → (j+1)*layerCount F (j+1) ≤ (L-j)*layerCount F j)
    (hd : 1 ≤ d) :
    mass F (d+1) * volume L d ≤ mass F d * volume L (d+1) := by
  have hv : volume L 1 = L+1 := by rw [volume_succ,volume_zero];simp [Nat.add_comm]
  have hstep (j : ℕ) (hj : 1 ≤ j) :
      layerCount F (j+1) * volume L j ≤ mass F j * L.choose (j+1) := by
    induction j,hj using Nat.le_induction with
    | base =>
      rw [hv,Nat.mul_comm]
      exact Nat.mul_le_mul hbase h₁
    | succ j hj ih =>
      have hdiag : layerCount F (j+1) * volume L (j+1) ≤ mass F (j+1)*L.choose (j+1) := by
        rw [volume_succ,mass_succ,Nat.mul_add,Nat.add_mul]
        exact Nat.add_le_add_right ih _
      apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos (j+1))
      calc
        _ = ((j+1+1) * layerCount F (j+1+1)) * volume L (j+1) :=
          (Nat.mul_assoc _ _ _).symm
        _ ≤ ((L-(j+1)) * layerCount F (j+1)) * volume L (j+1) :=
          Nat.mul_le_mul_right _ (hh _ (by omega))
        _ = (layerCount F (j+1) * volume L (j+1)) * (L-(j+1)) := by ring
        _ ≤ (mass F (j+1) * L.choose (j+1)) * (L-(j+1)) := Nat.mul_le_mul_right _ hdiag
        _ = _ := by rw [Nat.mul_assoc,← Nat.choose_succ_right_eq];simp only [Nat.succ_eq_add_one];ring
  rw [mass_succ,volume_succ,Nat.add_mul,Nat.mul_add]
  exact Nat.add_le_add (Nat.le_refl _) (hstep _ hd)

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

theorem staircase_inc (f : X → Y → Bool) :
    ∃ F : Finset (Finset (Fin ((Paths.signed f).rank - 1))),
      lower F ∧ mass F 1 = (Paths.signed f).rank ∧
      (∀ d, finrank ℝ (Halo.degree f d) = mass F d) ∧
      ∀ d, inc f d = layerCount F (d+1) := by
  have hs : 1 ≤ (Paths.signed f).rank := (degree_pos f 1).trans_eq (first_layer f)
  obtain ⟨F,h₁,h₂⟩ := staircase hs le_rfl
  have hm (d) : finrank ℝ (Halo.degree f d) = mass F d := h₂ d
  refine ⟨F,h₁,(hm 1).symm.trans (first_layer f),hm,?_⟩
  intro d
  rw [inc,hm,hm,mass_succ,Nat.add_sub_cancel_left]

end LogRank.Rigid
