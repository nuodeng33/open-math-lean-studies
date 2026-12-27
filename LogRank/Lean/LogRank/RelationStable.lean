module

public import LogRank.RelationMenu
public import LogRank.ProductCriterion
public import LogRank.SparseStable

/-!
A hypothetical hard table must expand under pointwise multiplication
by every small space of low-degree functions on either side. More
generally, a deficit forces a small nonempty support in the seed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank

open ProductGrowth Relations Matrix Finset Sparse
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {g H m a n : ℕ} {S : Space X}

/-- A nonzero seed function with a small support, unless the product
has almost the full tensor dimension. -/
theorem Stable.small_support (hs : Stable f m a) (hr : 2 ≤ (bitMatrix f).rank)
    (hH : height (bitMatrix f).rank ≤ H) (hg : 0 < g) (hg' : g ≤ H)
    (hp : 0 < dim S) (hk : Encoded S H) (h : Deficit f S g)
    (ha : 2*g*(64*H^3 + n + 1) ≤ a) :
    ∃ w ∈ S, w ≠ 0 ∧ (supp w).card * 2^n < Fintype.card X := by
  obtain ⟨w,hw,hn,hl⟩ := h.library hp hg hH hg' hk
  refine ⟨w,hw,hn,?_⟩
  by_contra! hm
  have he : (supp w).Nonempty := by
    by_contra h0
    apply hn
    funext x
    exact not_not.mp (fun hh => h0 ⟨x,(mem_supp w x).mpr hh⟩)
  obtain ⟨U,ht,hu⟩ := hl.big he
  have hb : Fintype.card X * Fintype.card Y ≤
      2^(64*H^3+n) * (U.card*(univ : Finset Y).card) := by
    rw [card_univ,pow_add]
    apply (Nat.mul_le_mul_right _ (hm.trans (Nat.mul_le_mul_right _ hu))).trans
    exact Nat.le_of_eq (by ac_rfl)
  have h2 : 0 < 2*g := by omega
  have hpos : 0 < retain (2*g) (bitMatrix f).rank :=
    (show 0 < (bitMatrix f).rank / 2 by omega).trans_le (half_le_retain hg)
  have hx := stable_rank_barrier hs _ _ hpos h2 ((le_retain h2).mp le_rfl) ha hb
  exact hx.not_ge ((rank_pullInputs (strip f U) id
    (Subtype.val : ↥(univ : Finset Y) → Y)).trans ht)

/-- Strict expansion for arbitrary real seed spaces, even with no
bound on the number of joint value patterns. -/
theorem Stable.expands (hs : Stable f H a) (hr : 2 ≤ (bitMatrix f).rank)
    (hH : height (bitMatrix f).rank ≤ H) (hg : 0 < g) (hg' : g ≤ H)
    (hp : 0 < dim S) (hk : Encoded S H)
    (he : S ≤ Submodule.span ℝ (Set.range (features f H).col)) (ha : 132*H^4 ≤ a) :
    g * ((bitMatrix f).rank * dim S) <
      g * dim (columns f * S) + (bitMatrix f).rank * dim S := by
  have hh := (height_pos _).trans_le hH
  have hcost : 2*g*(64*H^3+H^2+1) ≤ 132*H^4 := by
    have h₁ : H^2 ≤ H^3 := Nat.pow_le_pow_right hh (by decide)
    have h₂ : 1 ≤ H^3 := pow_pos hh _
    apply (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hg')
      (show 64*H^3+H^2+1 ≤ 66*H^3 by omega)).trans
    exact Nat.le_of_eq (by ring)
  by_contra! h
  obtain ⟨w,hw,hn,hu⟩ := hs.small_support hr hH hg hg' hp hk h (hcost.trans ha)
  have hx : ∃ x, w x ≠ 0 := by
    by_contra! h0
    exact hn (funext h0)
  have hv : Exposes (features f H) univ (supp w) := by
    obtain ⟨x,hx⟩ := hx
    exact ⟨w,he hw,⟨x,mem_univ _,hx⟩,fun y _ hy => (mem_supp w y).mpr hy⟩
  exact hu.not_ge ((hs.exposed ((Nat.mul_pos (by decide) (pow_pos hh 4)).trans_le ha) hv).trans
    (Nat.mul_le_mul_left _ (feature_bound le_rfl hH le_rfl)))

end LogRank
