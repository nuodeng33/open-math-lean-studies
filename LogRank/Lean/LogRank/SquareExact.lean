module

public import LogRank.SquareToggle

/-! Exact rank and the two directions of the finite test. -/

@[expose] public section
set_option autoImplicit false
namespace LogRank

open Sample
variable {A b j p r N : ℕ}

/-- For every large enough square Boolean host of real rank **exactly** r,
some r by r square has the prescribed editing witness. The threshold is a
single integer-valued polynomial in the bit length of r. -/
def ExactSquare (b j : ℕ) : Prop :=
  ∃ A p : ℕ, ∀ r : ℕ, 2 ≤ r → ∀ N : ℕ, r ≤ N → 2^(A*height r^p) ≤ N →
    ∀ g : Fin N → Fin N → Bool, (bitMatrix g).rank = r →
      HasSquare g r (r*(b*height r^j))

theorem Claim.exact_squares (h : Claim) (b j : ℕ) : ExactSquare b j := by
  obtain ⟨A,p,hh⟩ := h.squares b j
  exact ⟨A,p,fun r hr N _ hN g hg => hh r hr N hN g hg.le⟩

theorem ExactSquare.cap (h : ExactSquare b j) : PolySquare (b+1) j := by
  obtain ⟨A,p,h⟩ := h
  refine ⟨A+1,p+1,fun r hr N hN g hg => ?_⟩
  have hh := height_pos r
  have hs : height r ≤ height r^(p+1) := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_left _ (pow_pos hh _)
  have hp : r ≤ N := (lt_two_height r).le.trans
    ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (hs.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))).trans hN)
  have hN' : 2^(A*height r^p) ≤ N := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul (Nat.le_succ A) (Nat.pow_le_pow_right hh (Nat.le_succ _)))).trans hN
  by_contra hbad
  have hrig := (rigid_iff g).mpr hbad
  have hl : r*(b*height r^j)+(r-(bitMatrix g).rank) ≤ r*((b+1)*height r^j) := by
    rw [add_mul,one_mul,mul_add]
    exact Nat.add_le_add_left ((Nat.sub_le _ _).trans (Nat.le_mul_of_pos_right _
      (pow_pos hh _))) _
  obtain ⟨g',hg',hf⟩ := Rigid.raise hp hg (hrig.weaken hl)
  exact (rigid_iff _).mp hf (h r hr N hp hN' g' hg')

theorem claim_iff_exact_square (b j : ℕ) : Claim ↔ ExactSquare b j :=
  ⟨fun h => h.exact_squares b j, fun h => (claim_iff_square _ _).mpr h.cap⟩

/-- Hosts defeating every proposed quasipolynomial size bound. The
starting rank is arbitrary. There is no conclusion from a single host. -/
def ArbitraryRigid (b j : ℕ) : Prop :=
  ∀ A p r₀ : ℕ, ∃ r : ℕ, 2 ≤ r ∧ r₀ < r ∧ ∃ N : ℕ, r ≤ N ∧
    2^(A*height r^p) ≤ N ∧ ∃ g : Fin N → Fin N → Bool,
      (bitMatrix g).rank = r ∧ Rigid g r (r*(b*height r^j))

theorem not_claim_iff_rigid (b j : ℕ) : ¬ Claim ↔ ArbitraryRigid b j := by
  constructor
  · intro hh A p r₀
    have hbad : ¬ ExactSquare b j := fun h => hh ((claim_iff_exact_square b j).mpr h)
    unfold ExactSquare at hbad
    push Not at hbad
    obtain ⟨r,hr,N,hsize,hN,g,hg,hn⟩ := hbad (A+r₀+3) (p+1)
    have he := (rigid_iff _).mpr hn
    have hp := height_pos r
    have hx : height r ≤ height r^(p+1) := by
      rw [pow_succ]
      exact Nat.le_mul_of_pos_left _ (pow_pos hp _)
    have ht : A * height r^p ≤ A * height r^(p+1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (Nat.le_succ _))
    have hu := Nat.le_mul_of_pos_right r₀ (pow_pos hp (p+1))
    rw [add_mul,add_mul] at hN
    refine ⟨r,hr,?_,N,hsize,(Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans hN,
      g,hg,he⟩
    by_contra! hsmall
    have hl : 2^(r+1+1)*r ≤ N := by
      apply le_trans _ hN
      apply le_trans (Nat.mul_le_mul_left _ (lt_two_height r).le)
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hc := (computes_rank_succ g).cost_le
    rw [hg] at hc
    exact (he.communication (by omega) hl).not_ge hc
  · intro h hc
    obtain ⟨A,p,hh⟩ := hc.exact_squares b j
    obtain ⟨r,hr,_,N,hsize,hN,g,hg,he⟩ := h A p 0
    exact (rigid_iff _).mp he (hh r hr N hsize hN g hg)

end LogRank
