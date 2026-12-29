module

public import LogRank.PeriodDebit

/-! A rank step may lose density. A subgroup step spends that density without raising the rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {X Y : Type} {n k p q t : ℕ}

open Module
variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] {χ : I → G → ℝ}
  {h c m L d b s e r : ℕ} {f : X → G → Bool} {A : Finset X} {B S : Finset G}

theorem credit (hr : 0 < r) (ht : r*15^k < 16^k) (d n : ℕ) :
    0 < k ∧ 0 < n+k*(d+1) := by
  cases k with
  | zero => simp at ht; omega
  | succ k => exact ⟨by omega,by positivity⟩

theorem keep_iterations (hs : s ≤ r) (ht : r*15^k < 16^k) : s*15^k < 16^k :=
  (Nat.mul_le_mul_right _ hs).trans_lt ht

theorem nonempty_of_mass {R : Finset X} {T : Finset Y} (hr : R.Nonempty)
    (ht : R.card ≤ m * T.card) : T.Nonempty :=
  card_pos.mp (Nat.pos_of_mul_pos_left (hr.card_pos.trans_le ht))

theorem descent [Nonempty I] (hp : 0 < L) (N : ℕ) (hN : N ≤ fuel L c)
    (hG : Spread.Binary G) (hχ : Signs χ) (ha : A.Nonempty) (hb : B.Nonempty)
    (hn : Fintype.card G ≤ 2^n * B.card) (hf : Fast f c)
    (hr : size f A B < 2^L)
    (ht : size f A B * 15^k < 16^k) (hd : n + k*(loss L c+1) ≤ N) :
    Block f A B (N * stepBits L c + 2) := by
  induction N generalizing G A n k with
  | zero =>
    have := (credit (positive_size f ha hb) ht (loss L c) n).2
    omega
  | succ N ih =>
    have hn' : n ≤ fuel L c := by omega
    have hN' := (Nat.le_succ N).trans hN
    rw [Nat.succ_mul,add_comm (N*stepBits L c),add_assoc]
    rcases step hG hχ ha hb hn hf hr hp hn' with h|⟨R,hR,V,hV,hm,hl,hdrop⟩|⟨H,x,hi,hg⟩
    · exact h.mono (by omega)
    · have hsmall := smaller f hR hV
      cases k with
      | zero =>
        have := (credit (positive_size f ha hb) ht (loss L c) n).1
        omega
      | succ k =>
        rw [Nat.succ_mul] at hd
        have hrec := ih hN' hG hχ (nonempty_of_mass ha hm) (nonempty_of_mass hb hl)
          (combine hn hl) hf (hsmall.trans_lt hr) (progress ht hdrop) (by omega)
        exact (hrec.expand hR hV hm hl).mono (by unfold stepBits;omega)
    obtain ⟨hnp,hb',hm⟩ := debit hG hn hi hg
    have hsmall := coset_size f A B H x
    have hrec := ih hN' (binary_in hG H) (hχ.restrict H) ha (nonempty_of_mass hb hm)
      hb' (hf.inside H x) (hsmall.trans_lt hr) (keep_iterations hsmall ht) (by omega)
    exact (hrec.of_window hm).mono (by unfold stepBits;omega)

theorem large [Nonempty I] (hG : Spread.Binary G) (hχ : Signs χ) (hf : Fast f c)
    (ha : A.Nonempty) (hp : 0 < L) (hr : size f A univ < 2^L) :
    Block f A univ (blockBits L c) :=
  descent hp (fuel L c) le_rfl hG hχ ha univ_nonempty
    (n := 0) (by rw [card_univ,pow_zero,one_mul]) hf hr (iterations hr) (by rw [zero_add]; exact le_rfl)

end LogRank.Periods
