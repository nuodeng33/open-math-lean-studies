module

public import LogRank.SparseRound

/-! The sum of the successive area costs is bounded by a geometric
series. The original error color and rank cap are unchanged. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SparsePhase

open Finset LogRank.Positive
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {b : Bool} {R d j : ℕ}

def areaCost (j : ℕ) := 25000*2^j

omit [Fintype X] [Fintype Y] in
theorem pay (j : ℕ) : charge (8*2^(j+1))+areaCost j ≤ areaCost (j+1) := by
  unfold charge trials areaCost
  rw [pow_succ]
  have := Nat.two_pow_pos j
  omega

theorem finish [Nonempty X] [Nonempty Y] (h : SparseAt f b d)
    (hr : (bitMatrix f).rank ≤ R) (hd : 0 < d) (hj : R+1 ≤ d*4^j) :
    ∃ (S : Finset X) (T : Finset Y),
      Fintype.card X*Fintype.card Y ≤ 2^areaCost j*(S.card*T.card) ∧
      R*misses f S T b ≤ S.card*T.card := by
  induction j generalizing X Y d with
  | zero =>
    refine ⟨univ,univ,?_,?_⟩
    · rw [card_univ,card_univ]
      exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    rw [card_univ,card_univ]
    exact (Nat.mul_le_mul_right _ (show R ≤ 2*d by omega)).trans h
  | succ j ih =>
    let B := 8*2^(j+1)
    have hb : 64*(R+1) ≤ d*B^2 := by
      apply (Nat.mul_le_mul_left 64 hj).trans_eq
      unfold B
      rw [mul_pow,← pow_mul,Nat.mul_comm (j+1) 2,pow_mul]
      ring
    obtain ⟨A,D,ha,h₁⟩ := step h hr hd hb
    have hp : 0 < A.card*D.card := Nat.pos_of_mul_pos_left
      ((Nat.mul_pos Fintype.card_pos Fintype.card_pos).trans_le ha)
    let _ := (card_pos.mp (Nat.pos_of_mul_pos_right hp)).to_subtype
    let _ := (card_pos.mp (Nat.pos_of_mul_pos_left hp)).to_subtype
    have he : R+1 ≤ (4*d)*4^j := by rw [Nat.mul_comm 4 d,Nat.mul_assoc,← pow_succ']; exact hj
    have hk : (bitMatrix (block f A D)).rank ≤ R :=
      (rank_pullInputs f (Subtype.val : ↥A → X) (Subtype.val : ↥D → Y)).trans hr
    obtain ⟨S,T,hs,ht⟩ := ih h₁ hk (by omega) he
    rw [Fintype.card_coe,Fintype.card_coe] at hs
    refine ⟨ambient S,ambient T,?_,?_⟩
    · rw [stable_ambient_card,stable_ambient_card]
      apply (ha.trans (Nat.mul_le_mul_left _ hs)).trans
      rw [← Nat.mul_assoc,← pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (pay j))
    rw [SignTest.miss_ambient,stable_ambient_card,stable_ambient_card]
    exact ht

theorem patch [Nonempty X] [Nonempty Y] (hr : (bitMatrix f).rank ≤ R)
    (hj : R+1 ≤ 4^j) : SignTest.Patch f R (areaCost j) := by
  obtain ⟨b,h⟩ := minority f
  obtain ⟨S,T,hs,ht⟩ := finish h hr (by decide) (by simpa using hj : R+1 ≤ 1*4^j)
  exact ⟨S,T,b,hs,ht⟩

end LogRank.SparsePhase
