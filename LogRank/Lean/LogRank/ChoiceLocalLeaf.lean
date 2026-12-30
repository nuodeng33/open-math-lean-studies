module

public import LogRank.ChoiceLocalShort

/-! The near-extremal table remains expensive on every rectangle retaining a sixteenth on each side, even with signed error one half. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ChoiceLocal

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle SlotEntropy PairLaw SlotMove SlotMix SlotVariance PairBlock ChoiceWeight
open scoped Kronecker
variable {D T : Type} {s j ℓ : ℕ} {M t ε p : ℝ}

open JointAddress (large retain Resists)

theorem withstand (hn : 16 ≤ n) (hk : 2^12*k ≤ letters n) :
    Resists (SlotMix.exampleTable n) k 4 := by
  let _ : Nonempty (Fin (slots n)) := ⟨⟨0,slots_pos n⟩⟩
  intro R S hR hS p F hF
  have hu := retain hR
  have hv := retain hS
  have hu' : (large R 5).Nonempty :=
    card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hu))
  have hv' : (large S 5).Nonempty :=
    card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hv))
  obtain ⟨x,hx,y,hy,h₁,h₂⟩ := crossed hu' hv'
    (exceptions p.P (2^n)) (exceptions p.Q (2^n))
    (fun _ h => short hn hk p.unitP p.boundP h hv)
    (fun _ h => short hn hk p.unitQ p.boundQ h hu)
  have h₃ : Easy (2^n) (padded p.P x) y := by
    by_contra h
    exact h₁ (mem_filter.mpr ⟨mem_univ _,h⟩)
  have h₄ : Easy (2^n) (padded p.Q y) x := by
    by_contra h
    exact h₂ (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hl := ProductRate.pull (show Lift F p.P p.Q k from hF) (inc R x) (inc S y)
  by_contra! hd
  have he := robust (family_a (4*n)) (family_b (4*n)) (by positivity) (scale_le hn)
    (P := p.P.submatrix (inc R x) id) (Q := p.Q.submatrix (inc S y) id)
    (fun i => p.unitP (inc R x i)) (fun j => p.unitQ (inc S y j))
    h₃ h₄ (Nat.cast_nonneg k) hl (by norm_num : (0:ℝ) ≤ 1/2)
  have hs := he (fun i j => by
    have hh := hd (inc R x i) (inc S y j)
    change |Paths.signed (SlotLetters.H (4*n)) (i.val y) (j.val x) -
      F (inc R x i) (inc S y j)| ≤ 1/2 at hh
    rw [SlotLetters.signal] at hh
    exact hh)
  rw [amplitude] at hs
  have hu₀ : (0:ℝ) < letters n := by exact_mod_cast lt_trans (by omega : 0 < n) (SlotMix.large n)
  linarith only [hs,hu₀,show (2:ℝ)^12*k ≤ letters n from by exact_mod_cast hk]

end LogRank.ChoiceLocal
