module

public import LogRank.RankGuard

/-!
Derive all three joint tests without importing a stability assumption
on a product table. The bounded residual test follows already from
projected expansion by intersecting with the actual column space.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Unified

open Dilute Exceptional Sparse ProductGrowth Finset Matrix Relations

variable {X Y : Type} [Fintype X] [Fintype Y]
    {f : X → Y → Bool} {H g K l : ℕ}

theorem Guard.reject [Nonempty X] (h : Guard f H) {w : X → ℝ}
    (ht : Fintype.card X ≤ (supp w).card * 2^(H^2))
    (hg : 0 < g) (hg' : g ≤ H) (hc : l + H^2 ≤ price H)
    (hu : Library (Thin f (retain (2*g) (bitMatrix f).rank)) (supp w) (2^l)) : False := by
  have hn := Nat.pos_of_mul_pos_right ((Fintype.card_pos (α := X)).trans_le ht)
  obtain ⟨A,ha,hb⟩ := hu.big (card_pos.mp hn)
  apply h.big A _ hg (hg'.trans h.limit) hc ha
  rw [pow_add,← Nat.mul_assoc,Nat.mul_comm A.card]
  exact ht.trans (Nat.mul_le_mul_right _ hb)

theorem Guard.expands [Nonempty X] (h : Guard f H) : Expanding f H := by
  intro U hu hk S he hp
  by_contra! hn
  have hd : dim S ≤ 2^(H^2) :=
    (ProductGrowth.mono he).trans ((finrank_span_range_col _).trans_le
      (feature_bound le_rfl h.height le_rfl))
  obtain ⟨w,hw,hz,hl⟩ := projection_library h.height h.pos le_rfl hu hk hp hd le_rfl hn
  apply h.reject (h.spread w (he hw) hz) h.pos le_rfl _ hl
  have h₁ := Nat.pow_le_pow_right h.pos (by decide : 5 ≤ 6)
  have h₂ := Nat.pow_le_pow_right h.pos (by decide : 2 ≤ 6)
  have h₃ := Nat.pow_le_pow_right h.pos (by decide : 1 ≤ 6)
  rw [pow_one] at h₃
  unfold price Measurement.price
  omega

theorem Guard.no_seed [Nonempty X] (h : Guard f H) : ¬ SeedDrop f H := by
  rintro ⟨S,g,hp,hg,hg',he,hd,hs⟩
  obtain ⟨w,hw,hz,hl⟩ := hd.library hp hg h.height hg' he
  have ht : Fintype.card X ≤ (supp w).card * 2^(H^2) := by
    rcases hs with hs|hs
    · exact h.spread w (hs hw) hz
    exact (hs w hw hz).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (by rw [pow_two]; exact Nat.le_mul_of_pos_left _ h.pos)))
  apply h.reject ht hg hg' _ hl
  have h₁ := Nat.pow_le_pow_right h.pos (by decide : 3 ≤ 6)
  have h₂ := Nat.pow_le_pow_right h.pos (by decide : 2 ≤ 6)
  unfold price
  omega

omit [Fintype X] [Fintype Y] in
theorem enough_residual {r k : ℕ} (hr : 3 ≤ r) (hh : 3 ≤ H)
    (hk : r+1 ≤ k*2) : r+H ≤ H*k := by
  have h := Nat.mul_le_mul_left H hk
  nlinarith

omit [Fintype Y] in
theorem no_product (hx : Expanding f H) (hr : 3 ≤ (bitMatrix f).rank)
    (hh : 3 ≤ H) (hk : K ≤ H) : ¬ SmallProduct f (bitMatrix f).rank H K := by
  rintro ⟨c,B,V,S,hc,hB,_,_,hv,hs,hp,ht⟩
  let T := Submodule.span ℝ (Set.range B.col)
  have hu : columns f ≤ V ⊔ T := by
    unfold columns
    rw [← hc]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,hv i,B.col i,Submodule.subset_span (Set.mem_range_self i),
      funext fun x => sub_add_cancel _ _⟩
  have hl := ProductGrowth.mono (sup_le hu (le_sup_left : V ≤ V ⊔ T))
  have hj := plus (columns f) V
  have hdim : dim T = B.rank := finrank_span_range_col _
  have hm := (dim_sup V T)
  rw [dim_columns] at hj
  have hb : (bitMatrix f).rank+1 ≤ dim (columns f ⊓ V)*2 := by omega
  have hg := hx _ inf_le_left (enough_residual hr hh hb) S hs hp
  exact hg.not_ge ((ProductGrowth.mono (prod_le inf_le_right le_rfl)).trans
    (ht.trans (Nat.mul_le_mul_right _ hk)))

theorem Guard.joint [Nonempty X] (h : Guard f H) : Joint f H := by
  have hr := h.large
  have hh : 3 ≤ H := by
    by_contra! hn
    have ha := (lt_two_height _).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
      (h.height.trans (show H ≤ 2 by omega)))
    omega
  refine ⟨h.expands,h.no_witness,?_⟩
  rintro (hd|⟨K,_,hk,hk'⟩)
  · exact h.no_seed hd
  exact no_product h.expands (by omega) hh hk hk'

end LogRank.Unified
