module

public import LogRank.TurnsHardPad

/-! At each sufficiently large exact rank, a single symmetric table
forces a long message in every protocol with at most k turns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Turns

open LogRankConjecture
variable {r k N w : ℕ}

private theorem choose_width (hk : 1 ≤ k) (hr : 2*17^k ≤ r) :
    ∃ N : ℕ, 17 ≤ N ∧ 2*N^k ≤ r ∧ r+1 ≤ 2*(N+1)^k := by
  have h : ∃ n : ℕ, r < 2*n^k := by
    have hs := Nat.le_self_pow (by omega : k ≠ 0) (r+1)
    exact ⟨r+1,by omega⟩
  have hh := Nat.find_spec h
  have hl : 17 < Nat.find h := by
    by_contra! ht
    exact hh.not_ge ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht k)).trans hr)
  let N := Nat.find h - 1
  have hN : N+1 = Nat.find h := by unfold N; omega
  exact ⟨N,by omega,le_of_not_gt (Nat.find_min h (by omega : N < Nat.find h)),
    by rw [hN]; exact hh⟩

private theorem cost_scale (hk : 1 ≤ k) (hn : 17 ≤ N) (hr : r+1 ≤ 2*(N+1)^k)
    (hw : N ≤ 4*(w+2)) :
    ((r:ℝ)+1)^(k:ℝ)⁻¹ ≤ 16*w := by
  have h : r+1 ≤ (16*w)^k := by
    have hs : (2:ℕ) ≤ 2^k := Nat.le_self_pow (by omega) _
    apply (hr.trans (Nat.mul_le_mul_right _ hs)).trans
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  apply le_of_pow_le_pow_left₀ (by omega : k ≠ 0) (by positivity)
  rw [Real.rpow_inv_natCast_pow (by positivity) (by omega : k ≠ 0)]
  exact_mod_cast h

theorem hard_rank (hk : 1 ≤ k) (hr : 2*17^k ≤ r) :
    ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (f : X → X → Bool),
      Function.swap f = f ∧ (commMatrix f).rank = r ∧
      detCommComplexity f ≤ 2*height r+1 ∧
      ∀ l : List ℕ, l.length ≤ k → Play l f ∨ Play l (Function.swap f) →
        ∃ w ∈ l, ((r:ℝ)+1)^(k:ℝ)⁻¹ ≤ 16*w ∧ w ≤ l.sum := by
  obtain ⟨N,hn,h₁,h₂⟩ := choose_width hk hr
  obtain ⟨X,_,_,f,hf,hrank,hi,hc,hh⟩ := hard_both k (by omega : 12 < N)
  let n := r-2*N^k
  have hN : n+1 ≤ 2^height r := (Nat.succ_le_succ (Nat.sub_le _ _)).trans (lt_two_height _)
  refine ⟨X ⊕ Fin n,inferInstance,inferInstance,padRank n f,pad_symmetric n hf,
    (pad_rank hi hrank n).trans (Nat.add_sub_of_le h₁),?_,?_⟩
  · apply (pad_computes hi hc hN).cost_le.trans
    have ht := (paired_depth (by omega : 2 ≤ N) k).trans (Nat.mul_le_mul_left _ (height_mono h₁))
    have := height_pos r
    omega
  intro l hl hp
  rw [pad_symmetric n hf] at hp
  have h : Play l f := (hp.elim id id).pull Sum.inl Sum.inl
  obtain ⟨w,hw,ha,hb⟩ := hh l hl (Or.inl h)
  exact ⟨w,hw,cost_scale hk hn h₂ ha,hb⟩

end LogRank.Turns
