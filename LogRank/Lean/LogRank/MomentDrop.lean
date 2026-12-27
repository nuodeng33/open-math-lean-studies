module

public import LogRank.MomentScore

/-!
Convert the aggregate weighted test into an actual deterministic
rank drop against the entire other side. The large rectangle can
be different at every restriction of the original table.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Positive

open Finset Matrix
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {G : Bool → X → Y → ℝ} {t k r a p : ℕ}

def Drop (f : X → Y → Bool) (r b : ℕ) : Prop :=
  ∃ U : Finset X, Fintype.card X ≤ 2^b * U.card ∧ Thin f ((r+1)/2) U

private theorem side {x y u v : ℕ} (hy : 0 < y) (hp : x*y ≤ 2^k*(u*v)) (hv : v ≤ y) :
    x ≤ 2^k*u := by
  apply Nat.le_of_mul_le_mul_right _ hy
  rw [Nat.mul_assoc (2^k)]
  exact hp.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hv))

theorem Wins.drop [Nonempty X] [Nonempty Y] (h : Wins f G r t)
    (hc : ∀ b, Cost (G b) ((2:ℝ)^k)) (hr : (bitMatrix f).rank ≤ r) (hu : 4 ≤ r) :
    Drop f r (k*t+6) ∨ Drop (Function.swap f) r (k*t+6) := by
  obtain ⟨S,T,b,hst,he⟩ := h.extract hc
  have hl := rank_target S T b
  have hx := side (Fintype.card_pos (α := Y)) hst (card_le_univ T)
  have hy := side (Fintype.card_pos (α := X))
    (show Fintype.card Y*Fintype.card X ≤ 2^(k*t+2)*(T.card*S.card) by
      rwa [Nat.mul_comm (Fintype.card Y),Nat.mul_comm T.card]) (card_le_univ S)
  rcases Greedy.strip_of_edits (f := f) (b := 1) S T (target S T b)
    (by omega) hr (by omega) (by rw [Nat.one_mul]; exact he) with h|h
  · obtain ⟨U,_,hs,hh⟩ := h
    left
    refine ⟨U,?_,le_trans hh (by omega)⟩
    rw [show k*t+6=k*t+2+4 by omega,pow_add,mul_assoc]
    exact hx.trans (Nat.mul_le_mul_left _ (hs.trans (Nat.mul_le_mul_right _ (by decide))))
  obtain ⟨T',_,ht,hh⟩ := h
  right
  refine ⟨T',?_,le_trans hh (by omega)⟩
  rw [show k*t+6=k*t+2+4 by omega,pow_add,mul_assoc]
  exact hy.trans (Nat.mul_le_mul_left _ ht)

theorem no_drop (hs : Stable f 0 a) (hr : 2 ≤ (bitMatrix f).rank)
    (hb : 4*(k+1) ≤ a) : ¬ Drop f (bitMatrix f).rank k := by
  rintro ⟨U,hu,h₁⟩
  apply Exceptional.locked_of_stable hs hr (by decide : 0 < 2) hb U
    (by rwa [Nat.mul_comm U.card])
  apply le_trans h₁
  rw [Sparse.le_retain (by decide)]
  omega

def PolyScores : Prop :=
  ∃ A p : ℕ, ∀ (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → Bool),
    let r := (bitMatrix f).rank
    4 ≤ r → ∃ (G : Bool → X → Y → ℝ) (k t : ℕ),
      k*t ≤ A*height r^p ∧ (∀ b, Cost (G b) ((2:ℝ)^k)) ∧ Wins f G r t

theorem PolyScores.claim (h : PolyScores) : Claim := by
  obtain ⟨A,p,h⟩ := h
  apply (claim_iff_stable 0).mpr
  refine ⟨4*(A+7),p,fun R X Y _ _ f hf hs => ?_⟩
  let _ := hs.left
  let _ := hs.right
  have h₁ : 1 ≤ height R^p := one_le_pow₀ (height_pos _)
  by_cases hr : 4 ≤ (bitMatrix f).rank
  case neg =>
    exact Sparse.low_rank hs (by have := Nat.le_mul_of_pos_right (4*(A+7)) h₁; omega)
  obtain ⟨G,k,t,hb,hc,hw⟩ := h _ _ f hr
  have ha : 4*(k*t+6+1) ≤ 4*(A+7)*height R^p := by
    have h' := hb.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (height_mono hf) p))
    rw [Nat.mul_assoc,Nat.add_mul]
    omega
  rcases hw.drop hc le_rfl hr with hl|hl
  · exact (no_drop hs (by omega) ha hl).elim
  exact (no_drop hs.swap (by rw [swap_rank]; omega) ha (by rwa [swap_rank])).elim

end LogRank.Positive
