module

public import LogRank.BlockFourthObstruct

/-! It suffices to find the fourth-moment condition on one further rectangle in each restriction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockFourth

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BlockTilt BlockQuad BlockComm BlockMoment PairLaw
variable {s t l α β ρ γ : ℝ}


variable [Fintype X] [Fintype Y] {f : X → Y → Bool}

def Local (f : X → Y → Bool) (r k b : ℕ) :=
  ∀ (A : Finset X) (B : Finset Y), A.Nonempty → B.Nonempty →
    ∃ U ⊆ A, ∃ V ⊆ B, A.card ≤ 2^b*U.card ∧ B.card ≤ 2^b*V.card ∧
      (Witness (block f U V) (height r) k ∨ Witness (Function.swap (block f U V)) (height r) k)

theorem Witness.lifts [Nonempty Y] (h₀ : Witness f h k) : Available f h k h := by
  obtain ⟨I,_,a,B,H,hh⟩ := h₀.pass.available
  exact ⟨I,inferInstance,a,B,H,hh.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.zero_le _)))⟩

omit [Fintype X] [Fintype Y] in
theorem local_excludes (ha : Local f r k b) : ¬ Persistent f r k b := by
  rintro ⟨A,B,hA,hB,hc⟩
  obtain ⟨U,hu,V,hv,h₁,h₂,h₃⟩ := ha A B hA hB
  let _ := (Finset.card_pos.mp (Nat.pos_of_mul_pos_left (hA.card_pos.trans_le h₁))).to_subtype
  let _ := (Finset.card_pos.mp (Nat.pos_of_mul_pos_left (hB.card_pos.trans_le h₂))).to_subtype
  obtain ⟨h₄,h₅⟩ := hc U hu V hv h₁ h₂
  exact h₃.elim (fun h => h₄.2 h.lifts) (fun h => h₅.2 h.lifts)

theorem cost (hr : (commMatrix f).rank ≤ r) (hk : 0 < k)
    (ha : ∀ {I J : Type} [Fintype I] [Fintype J] (l : I ↪ X) (e : J ↪ Y),
       Local (fun i j => f (l i) (e j)) r k b) :
    detCommComplexity f ≤ 65000000*(height r)^5*k+(height r+1)*b := by
  by_contra! hn
  obtain ⟨I,J,_,_,l,e,hp⟩ := persistent hr hk hn
  exact local_excludes (ha l e) hp

end LogRank.BlockFourth
