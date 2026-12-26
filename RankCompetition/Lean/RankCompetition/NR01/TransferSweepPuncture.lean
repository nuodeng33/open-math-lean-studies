module

public import RankCompetition.NR01.TransferSweepRatios

/-! Restricting to any sufficiently large row set still requires
a two-dimensional overlap on the cut. The test vectors are
chosen once, before the row set is chosen. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module Real
open scoped Classical

namespace RankCompetition.NR01.Transfer
open RankCompetition.NR01.Odd Odd.Gon Fibers

variable {n r : ℕ} {p : Pair n r} {B : Finset (Fin r)} {W : Finset (Fin n)}
  {a b : Fin n → ℝ}

def punctured (p : Pair n r) (B : Finset (Fin r)) (W : Finset (Fin n)) :=
  (blockSpan p B).map (Odd.Slice.evalOn (Fin n) W) ⊓
    (blockSpan p Bᶜ).map (Odd.Slice.evalOn (Fin n) W)

lemma punctured_mem (h : a ∈ common p B) :
    (fun i : W => a i.val) ∈ punctured p B W :=
  ⟨Submodule.mem_map.mpr ⟨a,h.1,rfl⟩,Submodule.mem_map.mpr ⟨a,h.2,rfl⟩⟩

lemma Spread.punctured_dim (hs : Spread p B a b)
    (hw : allowance B.card Bᶜ.card < W.card) : 2 ≤ finrank ℝ (punctured p B W) := by
  by_contra! h
  obtain ⟨v,hv⟩ := finrank_le_one_iff.mp (Nat.le_of_lt_succ h)
  obtain ⟨s,hs'⟩ := hv ⟨fun i => a i.val,punctured_mem hs.left⟩
  obtain ⟨t,ht'⟩ := hv ⟨fun i => b i.val,punctured_mem hs.right⟩
  have he (i) (hi : i ∈ W) : s*v.val ⟨i,hi⟩ = a i :=
    congrArg (fun y : punctured p B W => y.val ⟨i,hi⟩) hs'
  have hf (i) (hi : i ∈ W) : t*v.val ⟨i,hi⟩ = b i :=
    congrArg (fun y : punctured p B W => y.val ⟨i,hi⟩) ht'
  have hu : ∀ i ∈ W, t*a i + (-s)*b i = 0 := by
    intro i hi
    rw [← he i hi,← hf i hi]
    ring
  have hz := (hs.restrict hw _ _ hu).1
  apply one_ne_zero (hs.restrict hw 0 1 ?_).2
  intro i hi
  simp [← hf i hi,hz]

variable [NeZero n]

theorem punctured_two (p : Pair n r) (hn : 4 ≤ n)
    (hw : allowance B.card Bᶜ.card < W.card) :
    2 ≤ finrank ℝ (punctured p B W) ∧ 2 ≤ finrank ℝ (punctured p.flip B W) := by
  obtain ⟨a,b,hs⟩ := common_spread p B hn
  obtain ⟨c,d,ht⟩ := common_spread p.flip B hn
  exact ⟨hs.punctured_dim hw,ht.punctured_dim hw⟩

theorem puncture_cap (p : Pair n r) (hn : 4 ≤ n) (h₇ : 7 ≤ r)
    (ha : 3*B.card ≤ 2*r) (hb : 3*Bᶜ.card ≤ 2*r)
    (ho : finrank ℝ (punctured p B W) ≤ 1) :
    8*W.card^2 ≤ (8+r%2)*2^r := by
  have hc : B.card + Bᶜ.card = r := by rw [card_add_card_compl,Fintype.card_fin]
  have hu := allowance_capacity (a := B.card) (b := Bᶜ.card) (by omega) (by omega) (by omega)
  rw [hc] at hu
  have hs : W.card ≤ allowance B.card Bᶜ.card := by
    by_contra! h
    have := (punctured_two p hn h).1
    omega
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 2)).trans hu

end RankCompetition.NR01.Transfer
