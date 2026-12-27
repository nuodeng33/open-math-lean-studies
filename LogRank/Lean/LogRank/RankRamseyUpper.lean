module

public import LogRank.LabelLayers

/-! For each positive depth the order can be taken arbitrarily
large with the same forbidden clique. All ranks are ordinary real
ranks of adjacency plus identity. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FourTree

open Finset Grid Signal LogRank.Positive
variable {n t m q N k u p : ℕ}

theorem alphabet_price (hn : 0 < n) :
    7 * alphabet n (width n) (n+1) ≤ 2^(7*(n+1)) := by
  have he (i : ℕ) : 4^i = 2^(2*i) := (pow_mul 2 2 i).symm
  rw [alphabet]
  apply (Nat.mul_le_mul (by decide : 7 ≤ 2^3)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4
      (width_bounds hn).2)))).trans
  rw [he n,he (n+1),show 4=2^2 by decide,← pow_add,← pow_add,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem rank_bits (hn : 0 < n) :
    unitRank n (alphabet n (width n) (n+1)) ≤ 2^(14*(n+1)*2^n) := by
  apply (Nat.pow_le_pow_left (Nat.pow_le_pow_left (alphabet_price hn) (2^n)) 2).trans
  rw [← pow_mul (2:ℕ),← pow_mul (2:ℕ)]
  exact le_of_eq (congrArg (fun i : ℕ => (2:ℕ)^i) (by ring))

theorem graph_price (N : ℕ) (hn : 0 < n) :
    (unitRank n (alphabet n (width n) (n+1))^copies N (width n))^(3^n) ≤
      2^(56*(Nat.log 2 N+width n)*2^n) := by
  apply (Nat.pow_le_pow_left (Nat.pow_le_pow_left (rank_bits hn) _) _).trans
  rw [← pow_mul (2:ℕ),← pow_mul (2:ℕ)]
  apply Nat.pow_le_pow_right (by decide)
  have hp := (copies_bounds N (t := width n) (by unfold width; positivity)).2
  apply le_trans _ ((Nat.mul_le_mul_left (14*2^n) hp).trans_eq
    (show 14*2^n*(4*(Nat.log 2 N+width n))=56*(Nat.log 2 N+width n)*2^n by ring))
  unfold width
  exact le_of_eq (by ring)

theorem small_rank (hn : 0 < n) (N : ℕ) :
    ∃ g : Layer N, Function.swap g = g ∧ (∀ i, g i i = true) ∧
      (bitMatrix g).rank^(3^n) ≤ 2^(56*(Nat.log 2 N+width n)*2^n) ∧
      ¬ Clique g (2*width n) := by
  obtain ⟨g,hs,hd,hr,hc⟩ := label_graph N hn
  exact ⟨g,hs,hd,(Nat.pow_le_pow_left hr _).trans (graph_price N hn),hc⟩

theorem rank_ramsey (hn : 0 < n) (hN : 2^width n ≤ N) :
    ∃ g : Layer N, Function.swap g = g ∧ (∀ i, g i i = true) ∧
      (bitMatrix g).rank^(3^n) ≤ N^(112*2^n) ∧ ¬ Clique g (2*width n) := by
  obtain ⟨g,hs,hd,hr,hc⟩ := small_rank hn N
  refine ⟨g,hs,hd,hr.trans ?_,hc⟩
  have hp : 0 < N := (Nat.two_pow_pos _).trans_le hN
  have he := Nat.log_mono_right (b := 2) hN
  rw [Nat.log_pow (by decide)] at he
  apply le_trans _ (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hp.ne') _)
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith only [Nat.mul_le_mul_right (2^n) he]

end LogRank.FourTree
