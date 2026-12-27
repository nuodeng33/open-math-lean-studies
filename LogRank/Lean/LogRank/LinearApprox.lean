module

public import LogRank.LinearThreshold
public import LogRank.Round
public import LogRank.Hadamard
public import LogRank.SparseStable

/-! A protocol criterion at error 1/(4r+4). Rounding still removes
a fraction of order 1/log r of the ordinary rank. -/

@[expose] public section
set_option autoImplicit false

namespace LogRank

variable {X Y : Type} {r k n d a : ℕ}

theorem det_linear {M B : Matrix (Fin n) (Fin n) ℝ}
    (hr : 4 * height r + 2 ≤ r) (hn : n = trimmedRank r + 1)
    (hm : ∀ i j, M i j = 0 ∨ M i j = 1) (hb : B.rank ≤ (r+1)/2)
    (he : ∀ i j, |M i j - B i j| ≤ linearRadius r) : M.det = 0 := by
  subst n
  obtain ⟨hn,_,hq,_⟩ := trimmed_spec hr
  by_contra hd
  have hsq := squared_det_bound (M := M) (B := B) (by omega) hq (linearRadius_pos r)
    hm hb he
  exact (hsq.trans_lt (trim_budget hr)).not_ge
    (one_le_pow₀ (RealMenu.boolean_det_ge_one _ hm hd))

theorem linear_thin [Fintype Y] {f : X → Y → Bool} {S : Finset X}
    (hr : 4 * height r + 2 ≤ r)
    (L : Submodule ℝ (Y → ℝ)) (hL : Module.finrank ℝ L ≤ (r+1)/2)
    (h : ∀ x ∈ S, ∃ z ∈ L, dist ((bitMatrix f).row x) z < linearRadius r) :
    Thin f (trimmedRank r) S :=
  rank_round_of_det (fun _ _ => det_linear hr rfl) L hL h

variable [Fintype X] [Fintype Y] {f : X → Y → Bool}

theorem strip_of_free_linear (hr : 4 * height r + 2 ≤ r) (hk : 0 < k)
    (h : freeMenuMin f ((r+1)/2) k < linearRadius r) :
    StripLibrary f (trimmedRank r) k := by
  rcases min_lt_iff.mp h with hl | ht
  · exact Or.inl (library_of_freeMenu_lt hk hl (fun L hL _ => linear_thin hr L hL))
  · exact Or.inr (library_of_freeMenu_lt hk ht (fun L hL _ => linear_thin hr L hL))

theorem Stable.no_strip_cover {g s : ℕ} (hs : Stable f d a) (hp : 0 < s) (hg : 0 < g)
    (hr : g*s+(bitMatrix f).rank ≤ g*(bitMatrix f).rank)
    (ha : g*(n+1) ≤ a) : ¬ Library (Thin f s) Finset.univ (2^n) := by
  intro h
  obtain ⟨S,_,hc,ht⟩ := h.extracts (Nat.two_pow_pos n) (thin_empty f s)
    (fun _ _ hsub he => he.subset hsub) Finset.univ
  rw [Finset.card_univ] at hc
  have hm : Fintype.card X * Fintype.card Y ≤ 2^n * (S.card*(Finset.univ : Finset Y).card) := by
    rw [Finset.card_univ,← mul_assoc]
    exact Nat.mul_le_mul_right _ hc
  have hlt := Sparse.stable_rank_barrier hs S Finset.univ hp hg hr ha hm
  exact hlt.not_ge ((rank_pullInputs (strip f S) id
    (Subtype.val : ↥(Finset.univ : Finset Y) → Y)).trans ht)

theorem Stable.linear_barrier (hs : Stable f d a) (hr : 4*height (bitMatrix f).rank+2 ≤
    (bitMatrix f).rank) (ha : (4*height (bitMatrix f).rank+1)*(n+1) ≤ a) :
    linearRadius (bitMatrix f).rank ≤
      freeMenuMin f (((bitMatrix f).rank+1)/2) (2^n) := by
  obtain ⟨ht,_,_,_,_,hd⟩ := trimmed_spec hr
  have hp : 0 < trimmedRank (bitMatrix f).rank := by omega
  by_contra! he
  rcases strip_of_free_linear hr (Nat.two_pow_pos _) he with hl | hc
  · exact hs.no_strip_cover hp (Nat.succ_pos _) hd ha hl
  · exact hs.swap.no_strip_cover hp (Nat.succ_pos _) (by rw [swap_rank f]; exact hd) ha hc

/-- The same budget as the exact formulation, at reciprocal precision. -/
def PolyLinearApprox : Prop :=
  ∃ A p : ℕ, ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
    let r := (bitMatrix f).rank
    freeMenuMin f ((r+1)/2) (2^(A * height r ^ p)) < linearRadius r

private theorem linear_charge (A p H : ℕ) (h : 1 ≤ H) :
    (4*H+1)*(A*H^p+1) ≤ 8*(A+1)*H^(p+1) ∧
      4*H+4 ≤ 8*(A+1)*H^(p+1) := by
  have h1 : 1 ≤ H ^ p := one_le_pow₀ h
  constructor
  · have hx : A * H ^ p + 1 ≤ (A+1)*H^p := by rw [add_mul,one_mul]; omega
    refine (Nat.mul_le_mul (by omega : 4*H+1 ≤ 8*H) hx).trans ?_
    exact le_of_eq (by ring)
  · have hh : H ≤ (A+1)*H^(p+1) := by
      rw [pow_succ,← mul_assoc]
      exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) h1)
    rw [mul_assoc 8]
    omega

theorem claim_iff_linear_approx : Claim ↔ PolyLinearApprox := by
  constructor
  · intro hc
    obtain ⟨A,p,h⟩ := claim_iff_real_menu.mp hc
    refine ⟨A,p,fun X Y _ _ f => ?_⟩
    have he := (realMenuMin_zero_iff f _ (Nat.two_pow_pos _)).mp (h X Y f)
    exact ((freeMenuMin_zero_iff f _ (Nat.two_pow_pos _)).mpr he).trans_lt (linearRadius_pos _)
  rintro ⟨A,p,h⟩
  apply (claim_iff_stable 0).mpr
  refine ⟨8*(A+1),p+1,fun R X Y _ _ f hf hs => ?_⟩
  have hcost := Nat.mul_le_mul_left (8*(A+1))
    (Nat.pow_le_pow_left (height_mono hf) (p+1))
  obtain ⟨h₁,h₂⟩ := linear_charge A p _ (height_pos (bitMatrix f).rank)
  by_cases hr : 4*height (bitMatrix f).rank+2 ≤ (bitMatrix f).rank
  · exact False.elim ((h X Y f).not_ge (hs.linear_barrier hr (h₁.trans hcost)))
  · exact Sparse.low_rank hs ((by omega : (bitMatrix f).rank+2 <
      4*height (bitMatrix f).rank+4).trans_le (h₂.trans hcost))

end LogRank
