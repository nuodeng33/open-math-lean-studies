module

public import LogRank.ProductMenu

/-! Quantitative sufficient condition from a single product estimate.
The degrees and the multipliers may change at each restriction. -/

@[expose] public section
set_option autoImplicit false

namespace LogRank
open ProductGrowth
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {r R H K m a : ℕ}

theorem Caps.size_cost (hr : height r ≤ H) (hK : K ≤ H) :
    Caps.size (2*K) (H^2) r * 2^(H^2) ≤ 2^(1793*H^6) := by
  have hh := (height_pos r).trans_le hr
  have hl : 2*K ≤ 2^(2*H) := by
    calc
      _ ≤ 2*H := Nat.mul_le_mul_left _ hK
      _ ≤ 2*2^H := Nat.mul_le_mul_left _ (Nat.lt_two_pow_self.le)
      _ = 2^(H+1) := (pow_succ' _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hm : (2*K)^(H^2) ≤ 2^(2*H^3) := by
    apply (Nat.pow_le_pow_left hl _).trans
    rw [← pow_mul,show 2*H*H^2 = 2*H^3 by ring]
  have ha : 2*(2*K)^(H^2)+1 ≤ 2^(4*H^3) := by
    have ht : 1 ≤ H^3 := pow_pos hh _
    have hx : 1 ≤ 2^(2*H^3) := Nat.two_pow_pos _
    calc
      _ ≤ 2^2*2^(2*H^3) := by omega
      _ = 2^(2+2*H^3) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hd : Caps.depth (2*K) r ≤ 448*H^3 := by
    unfold Caps.depth
    apply (Nat.mul_le_mul (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hK) 2))
      (Nat.mul_le_mul_left 7 (by omega : height r+3 ≤ 4*H))).trans
    exact le_of_eq (by ring)
  unfold Caps.size
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ha _)).trans
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  refine (Nat.add_le_add (Nat.mul_le_mul_left _ hd)
    (Nat.pow_le_pow_right hh (by decide : 2 ≤ 6))).trans ?_
  exact le_of_eq (by ring)

theorem feature_bound (hf : (bitMatrix f).rank ≤ R) (hH : height R ≤ H) (hm : m ≤ H) :
    (features f m).rank ≤ 2^(H^2) := by
  apply (features_rank f m).trans
  have hh := (height_mono hf).trans hH
  refine (Nat.pow_le_pow_left ((lt_two_height _).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) hh)) m).trans ?_
  rw [← pow_mul,pow_two H]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left H hm)

omit [Fintype X] [Fintype Y] in
theorem features_span_mono (f : X → Y → Bool) (hm : m ≤ H) :
    Submodule.span ℝ (Set.range (features f m).col) ≤
      Submodule.span ℝ (Set.range (features f H).col) := by
  induction H,hm using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    refine ih.trans (Submodule.span_mono ?_)
    rintro _ ⟨v,rfl⟩
    refine ⟨Fin.cons none v,?_⟩
    funext x
    simp [Matrix.col_apply,features_apply,Fin.prod_univ_succ]

omit [Fintype X] [Fintype Y] in
theorem SmallProduct.pad (h : SmallProduct f r m K) (hm : m ≤ H) :
    SmallProduct f r H K := by
  obtain ⟨c,A,V,S,hc,hA,hv,h₁,hg,hs,hp,h⟩ := h
  exact ⟨c,A,V,S,hc,hA,hv,h₁,hg,hs.trans (features_span_mono _ hm),hp,h⟩

theorem no_small_product (hf : (bitMatrix f).rank ≤ R) (hr : 2 ≤ (bitMatrix f).rank)
    (hH : height R ≤ H) (hm : m ≤ H) (hp : 0 < K) (hK : K ≤ H)
    (hs : Stable f H (7176*H^6)) : ¬ SmallProduct f (bitMatrix f).rank m K := by
  have hd := (height_pos R).trans_le hH
  have he := pow_pos hd 6
  intro h
  exact hs.product_obstruction hr hp (pow_pos hd _) (feature_bound hf hH le_rfl)
    (Caps.size_cost ((height_mono hf).trans hH) hK) (by omega) (h.pad hm)

/-- It suffices to obtain such a product on one side, which may depend on
the entire table. One pair of polynomial bounds applies to all sizes. -/
def PolyProduct : Prop :=
  ∃ A p : ℕ, ∀ (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → Bool), 2 ≤ (bitMatrix f).rank →
    let r := (bitMatrix f).rank
    ∃ m K : ℕ, 0 < K ∧ m ≤ A*height r^p ∧ K ≤ A*height r^p ∧
      (SmallProduct f r m K ∨ SmallProduct (Function.swap f) r m K)

theorem PolyProduct.stable {A p : ℕ} (h : ∀ (X Y : Type) [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (f : X → Y → Bool), 2 ≤ (bitMatrix f).rank →
      let r := (bitMatrix f).rank
      ∃ m K : ℕ, 0 < K ∧ m ≤ A*height r^p ∧ K ≤ A*height r^p ∧
        (SmallProduct f r m K ∨ SmallProduct (Function.swap f) r m K))
    (hH : height R ≤ H) (hA : A*height R^p ≤ H) : StableRule R H (7176*H^6) := by
  intro X Y _ _ f hf hs
  let _ := hs.left
  let _ := hs.right
  by_contra! hr
  obtain ⟨m,K,hp,hm,hK,hh⟩ := h X Y f hr
  have hb := (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (height_mono hf) p)).trans hA
  rcases hh with h|h
  · exact no_small_product hf hr hH (hm.trans hb) hp (hK.trans hb) hs h
  exact no_small_product (by rw [swap_rank]; exact hf)
    (by rw [swap_rank]; exact hr) hH (hm.trans hb) hp (hK.trans hb) hs.swap
    (by rw [swap_rank]; exact h)

theorem PolyProduct.claim (h : PolyProduct) : Claim := by
  obtain ⟨A,p,h⟩ := h
  apply PolyHalf.claim
  refine ⟨21528*(A+1)^7,(p+1)*7+1,fun R => ?_⟩
  let H := (A+1)*height R^(p+1)
  have ht := height_pos R
  have hH : height R ≤ H := by
    unfold H
    rw [pow_succ,← mul_assoc]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) (pow_pos ht _))
  have hA : A*height R^p ≤ H :=
    Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_right ht (Nat.le_succ _))
  have hh := (PolyProduct.stable h hH hA).half
  intro X Y _ _ f hf
  apply (hh _ _ f hf).mono le_rfl
  apply Nat.pow_le_pow_right (by decide)
  have h1 : 2*H+1 ≤ 3*H := by omega
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)).trans ?_
  apply le_of_eq
  unfold H
  rw [pow_succ (height R) ((p+1)*7),pow_mul]
  ring

end LogRank
