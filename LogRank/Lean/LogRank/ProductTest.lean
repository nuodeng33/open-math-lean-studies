module

public import LogRank.GibbsInteraction

/-! A necessary local inequality for any failure of log-rank. Each
experiment consists of two independent changes of marginal law. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Correlation
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} {b : Bool} {p : X → ℝ} {q : Y → ℝ}
    {a H : ℕ} {e : ℝ}

def Restrained (f : X → Y → Bool) (b : Bool) (p : X → ℝ) (q : Y → ℝ) (H : ℕ) : Prop :=
  ∀ u v, Law u → Law v →
    H*difference (bad f b) p q u v ≤ interaction (bad f b) p q*(relative u p+relative v q)

theorem product_witness (h : Packed f H) :
    ∃ b p q, Law p ∧ Law q ∧ (∀ x, 0 < p x) ∧ (∀ y, 0 < q y) ∧
      2*(div p+div q) ≤ 5 ∧ 0 < interaction (bad f b) p q ∧
      Restrained f b p q H := by
  obtain ⟨b,e,hc⟩ := h.density
  have hp := (height_pos _).trans_le h.size
  have ha : 2048*H ≤ trial H := by
    have ht : 1 ≤ H*(H^2+1) := Nat.mul_pos hp (Nat.succ_pos _)
    unfold trial Correlation.exponent order
    nlinarith only [Nat.mul_le_mul_left H ht]
  have hn : 512 ≤ trial H := by omega
  obtain ⟨p,q,hq⟩ := quiet hc (Nat.le_trans (by decide : 40 ≤ 512) hn)
  have hz := hq.kept hn
  exact ⟨b,p,q,hq.best.left,hq.best.right,hq.rows,hq.cols,hq.paid,
    by linarith only [hz,hq.pos],fun _ _ => hq.ratio hn (show 64*H ≤ trial H by omega)⟩

def EntropyTest : Prop :=
  ∃ A t : ℕ, ∀ (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → Bool) (b : Bool) (p : X → ℝ) (q : Y → ℝ),
      Law p → Law q → (∀ x, 0 < p x) → (∀ y, 0 < q y) →
      2*(div p+div q) ≤ 5 → 0 < interaction (bad f b) p q →
      ¬ Restrained f b p q (A*height (bitMatrix f).rank^t)

theorem Restrained.mono (h : Restrained f b p q H)
    (hp : Law p) (hq : Law q) (h₁ : ∀ x, 0 < p x) (h₂ : ∀ y, 0 < q y)
    (hi : 0 < interaction (bad f b) p q) (ha : a ≤ H) :
    Restrained f b p q a := by
  intro u v hu hv
  rcases le_total 0 (difference (bad f b) p q u v) with ht|ht
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) ht).trans (h _ _ hu hv)
  exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) ht).trans
    (mul_nonneg hi.le (add_nonneg (hu.relative_nonneg hp h₁) (hv.relative_nonneg hq h₂)))

theorem EntropyTest.claim (h : EntropyTest) : Claim := by
  obtain ⟨A,t,h⟩ := h
  by_contra hn
  obtain ⟨X,Y,_,_,f,H,ha,hf⟩ := family_of_failure hn A t
  let _ := hf.stable.left
  let _ := hf.stable.right
  obtain ⟨b,p,q,hp,hq,h₁,h₂,hc,hi,hs⟩ := product_witness hf
  exact h _ _ f b p q hp hq h₁ h₂ hc hi (hs.mono hp hq h₁ h₂ hi ha)

end LogRank.Signal
