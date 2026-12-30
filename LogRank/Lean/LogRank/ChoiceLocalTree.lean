module

public import LogRank.ChoiceLocalLeaf
public import LogRank.ChoiceLeafExact

/-! Use a leaf with mutually unbiased bases. The same logarithmic factor is now present at every level. -/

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

open ChoiceTree (Example)

theorem seed (hn : 16 ≤ n) (hl : limit n ≤ 2^d) :
    Example (4*n) d (6*(d+1)) (letters n/2^12) 4 := by
  let _ : Nonempty (Fin (slots n)) := ⟨⟨0,slots_pos n⟩⟩
  have hr := (rank_limit n).trans hl
  refine ⟨Domain n,Domain n,inferInstance,inferInstance,inferInstance,inferInstance,
    SlotMix.exampleTable n,letters_rank hn,hr,?_,fun j hj => withstand hn ?_⟩
  · exact (SlotMix.protocol hn).trans
      (Nat.mul_le_mul_left _ ((height_mono hr).trans_eq (binary _)))
  exact (Nat.mul_le_mul_left _ hj).trans (Nat.mul_div_le _ _)

theorem tree (hn : 16 ≤ n) (hl : limit n ≤ 2^d) (h : ℕ) :
    Example (4*n) (d+408*2^h) (6*(d+1)+200*3^h) (letters n/2^12) (4*3^h) := by
  induction h with
  | zero => exact (seed hn hl).weaken (by omega) (by omega) (by omega)
  | succ h ih =>
    obtain ⟨hr,hd,hm⟩ := ChoiceTree.control h
    have ht : 1 ≤ 3^h := Nat.one_le_pow _ _ (by decide)
    have hb := ih.extend hm (by omega) hr hd
    rw [pow_succ (2:ℕ) h,pow_succ (3:ℕ) h]
    exact hb.weaken (by omega) (by omega) (by omega)

private theorem enough (h : height r ≤ d) : r ≤ 2^d :=
  (lt_two_height _).le.trans (Nat.pow_le_pow_right (by decide) h)

theorem select_width (hd : 320 ≤ d) :
    ∃ n, 16 ≤ n ∧ limit n ≤ 2^d ∧ 2^d < limit (n+1) ∧ d+1 ≤ 20*(n+1) := by
  have hu : height (limit 16) ≤ d := (height_limit (by decide : 16 ≤ 16)).trans hd
  have ht : limit 16 ≤ 2^d := enough hu
  obtain ⟨n,hn,ha,hb⟩ := SlotMix.interval ht
  have hh := (height_mono hb.le).trans (height_limit (hn.trans (Nat.le_succ _)))
  rw [binary] at hh
  exact ⟨n,hn,ha,hb,hh⟩

end LogRank.ChoiceLocal
