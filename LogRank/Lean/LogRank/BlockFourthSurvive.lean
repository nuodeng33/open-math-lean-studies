module

public import LogRank.BlockCommScale
public import LogRank.BlockFourthCost
public import LogRank.BlockMomentWhite

/-! A single rectangle rules out all cheap ordered quadratic identities on every subsequent large subrectangle. -/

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

def Critical (f : X → Y → Bool) (r k : ℕ) : Prop :=
  (commMatrix f).rank ≤ r ∧ ¬ Available f (height r) k (height r)

def Persistent (f : X → Y → Bool) (r k b : ℕ) : Prop :=
  ∃ A : Finset X, ∃ B : Finset Y, A.Nonempty ∧ B.Nonempty ∧
    ∀ U ⊆ A, ∀ V ⊆ B, A.card ≤ 2^b*U.card → B.card ≤ 2^b*V.card →
    Critical (block f U V) r k ∧ Critical (Function.swap (block f U V)) r k

open Abundant

theorem critical [Nonempty X] [Nonempty Y] (hr : (commMatrix f).rank ≤ r)
    (hk : 0 < k)
    (hc : Balanced (Function.swap f) (2^(8*BlockComm.time r (height r) k (height r)))
        (2*(r+1))) : Critical f r k := by
  refine ⟨hr,fun h => ?_⟩
  obtain ⟨_,_,_,_,hp,hq,ha,hs,hw⟩ := h.small hk r
  exact ColumnCost.excludes hc hp hq ha hs hw

theorem persistent (hr : (commMatrix f).rank ≤ r) (hk : 0 < k)
    (hn : 65000000*(height r)^5*k+(height r+1)*b < detCommComplexity f) :
    ∃ (L J : Type) (_ : Fintype L) (_ : Fintype J) (l : L ↪ X) (e : J ↪ Y),
      Persistent (fun i j => f (l i) (e j)) r k b := by
  let p := BlockComm.time r (height r) k (height r)
  have hu : Cascade.price r (b+(8*p+3)) 0 < detCommComplexity f := by
    have he : Cascade.price r (b+(8*p+3)) 0 =
        BlockComm.bound r (height r) k (height r)+(height r+1)*b := by
      unfold BlockComm.bound Cascade.price p
      ring
    rw [he]
    exact lt_of_le_of_lt (Nat.add_le_add_right (BlockComm.bound_le le_rfl hk le_rfl) _) hn
  obtain ⟨L,J,_,_,l,e,_,m,A,B,_,hm,hc⟩ :=
    Cascade.witness hr (a := r+1) (p := b+(8*p+3))
      (j := 0) (by simp; omega) hu
  have hx := Cascade.uniform hc (Nat.succ_pos r) hm
  have hy := Cascade.uniform hc.swap (Nat.succ_pos r) hm
  refine ⟨L,J,inferInstance,inferInstance,l,e,A,B,hc.left.nonempty,hc.right.nonempty,?_⟩
  intro U hA V hB h₁ h₂
  let _ := (Finset.card_pos.mp (Nat.pos_of_mul_pos_left
    (hc.left.nonempty.card_pos.trans_le h₁))).to_subtype
  let _ := (Finset.card_pos.mp (Nat.pos_of_mul_pos_left
    (hc.right.nonempty.card_pos.trans_le h₂))).to_subtype
  let g := block (fun i j => f (l i) (e j)) U V
  have hg : (commMatrix g).rank ≤ r := (rank_pullInputs f
    (fun i : ↥U => l i) (fun j : ↥V => e j)).trans hr
  have hs : (commMatrix (Function.swap g)).rank ≤ r := by
    change ((commMatrix g)ᵀ).rank ≤ _
    rwa [rank_transpose]
  exact ⟨critical hg hk (hy.balance hB hA h₂ h₁),critical hs hk (hx.balance hA hB h₁ h₂)⟩

end LogRank.BlockFourth
