module

public import LogRank.ArcSwapPath

/-! Finite induction for the fourth moments.  At a replacement the number
of finished marks increases, and at a split the total number increases. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc.Swap

open Equiv Finset Real Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z U V : Type} [Fintype Z] [Fintype U] [Fintype V] {d k h n m s : ℕ}
    {H G J : Op Z d} {f : Coef Z d} {r t u a b C X : ℝ}

variable {M : ℝ → Rect Z d U} {Q : ℝ → Rect Z d V}

def Bounds (r : ℝ) (H : Op Z d) (f : Coef Z d) (k : ℕ) (C X : ℝ)
    (Q : ℝ → Rect Z d V) : Prop :=
  ∀ h, 1 ≤ h → h ≤ k → ∀ u : ℝ, 1 ≤ u → u^2*h ≤ (d:ℝ) →
    Weight d r^h * four d (strokes r (Q u) H f (k-h) h) ≤ C^h*X

private theorem walk (hM : ∀ u : ℝ, 1 ≤ u → ∀ i, M u (empty Z d) i = 0)
    (hQ : ∀ u : ℝ, 1 ≤ u → ∀ i, Q u (empty Z d) i = 0)
    (hm : Rate M) (hq : Rate Q) (he : ∀ u : ℝ, 1 ≤ u → Step (M u) (Q u) u)
    (hz : ∀ i, H (empty Z d) i = 0) (hf : DegreeLE f k) (hk : k+k = d)
    (hC : 1 ≤ C) (hr : (2:ℝ)^16*C*(d:ℝ)^3 ≤ r^2)
    (hx : Bounds r H f k C X Q) (hX : 0 ≤ X)
    (j n m : ℕ) (hj : 2*k ≤ n+2*m+j) (hp : 1 ≤ n+m) (hh : n+m ≤ k)
    (u : ℝ) (hu : 1 ≤ u) (hd : u^2*((n+m:ℕ):ℝ) ≤ d) :
    Weight d r^(n+m) * four d (array r H (M u) (Q u) f (k-(n+m)) n m) ≤
      16^n*C^(n+m)*X := by
  induction j using Nat.strong_induction_on generalizing n m u with
  | ind j ih =>
    cases n with
    | zero =>
      rw [Nat.zero_add,four_start,pow_zero,one_mul]
      rw [Nat.zero_add] at hp hh hd
      exact hx m hp hh u hu hd
    | succ n =>
      have h₁ := ih (j-1) (by omega) n (m+1) (by omega) (by omega) (by omega) u hu
        (by rwa [show n+(m+1)=n+1+m by omega])
      rw [show n+(m+1)=n+1+m by omega] at h₁
      have h₂ := fork_pay hM hQ hm hq hz hf hk hC hr hX
        (n := n) (m := m) (h := n+1+m) rfl hu hd (by
          intro t ht htd hh'
          rw [show n+1+m+1=n+2+m by omega] at htd hh' ⊢
          exact ih (j-1) (by omega) (n+2) m (by omega) (by omega) hh' t ht htd)
      apply (mul_le_mul_of_nonneg_left (four_step (he u hu) r H f (k-(n+1+m)) n m)
        (pow_nonneg (weight_nn _ _) _)).trans
      rw [mul_left_comm _ (8:ℝ),mul_add]
      exact (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
        (by norm_num : (0:ℝ) ≤ 8)).trans_eq (by rw [pow_succ (16:ℝ)]; ring)

theorem switch (hM : ∀ u : ℝ, 1 ≤ u → ∀ i, M u (empty Z d) i = 0)
    (hQ : ∀ u : ℝ, 1 ≤ u → ∀ i, Q u (empty Z d) i = 0)
    (hm : Rate M) (hq : Rate Q) (he : ∀ u : ℝ, 1 ≤ u → Step (M u) (Q u) u)
    (hz : ∀ i, H (empty Z d) i = 0) (hf : DegreeLE f k) (hk : k+k = d)
    (hC : 1 ≤ C) (hr : (2:ℝ)^16*C*(d:ℝ)^3 ≤ r^2)
    (hx : Bounds r H f k C X Q) : Bounds r H f k (16*C) X M := by
  intro h hp hh u hu hd
  have hC' := zero_lt_one.trans_le hC
  have h₀ := (mul_nonneg (pow_nonneg (weight_nn _ _) _) (four_nn _ _)).trans (hx h hp hh u hu hd)
  have hX : 0 ≤ X := nonneg_of_mul_nonneg_right h₀ (pow_pos hC' h)
  have hb := walk hM hQ hm hq he hz hf hk hC hr hx hX (2*k) h 0 (by omega) hp hh u hu hd
  rw [Nat.add_zero,four_end,← mul_pow] at hb
  exact hb

end LogRank.Square.Fast.Arc.Swap
