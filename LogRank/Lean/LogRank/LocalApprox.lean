module

public import LogRank.BasisApprox
public import LogRank.StableDrop

/-! A density test with a nonuniformly chosen spanning list. -/

@[expose] public section
set_option autoImplicit false

namespace LogRank
open Finset

variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool} {a d r b h : ℕ}

private theorem shrink_lt (hr : 2 ≤ r) :
    2 * (shrink r)^4 < r^4 := by
  have h : 5 * shrink r ≤ 4*r := by unfold shrink; omega
  have hm := Nat.pow_le_pow_left h 4
  rw [mul_pow, mul_pow] at hm
  have hp : 0 < r^4 := by positivity
  norm_num at hm
  omega

theorem Stable.no_dense_shrink (hs : Stable f d a) (hr : 2 ≤ (bitMatrix f).rank)
    (ha : 4*(h+1) ≤ a)
    (S : Finset X) (T : Finset Y)
    (hm : Fintype.card X * Fintype.card Y ≤ S.card*T.card*2^h) :
    shrink (bitMatrix f).rank < (bitMatrix (block f S T)).rank := by
  let _ := hs.left
  let _ := hs.right
  by_contra! hl
  let R := (bitMatrix f).rank
  have hR : 2 ≤ R := hr
  have hq : stableRank (block f S T) ≤ shrink R := max_le
    (show 1 ≤ shrink R by unfold shrink; omega) hl
  have hk : stableRank f = R := max_eq_right (by omega)
  have ht := (hs.weaken ha).rank S T
  rw [hk, pow_mul, pow_mul] at ht
  have hu : (R^4)^(h+1) ≤ 2^h * (shrink R ^4)^(h+1) := by
    have hpos : 0 < S.card*T.card :=
      Nat.pos_of_mul_pos_right ((Nat.mul_pos (Fintype.card_pos (α := X))
        (Fintype.card_pos (α := Y))).trans_le hm)
    apply Nat.le_of_mul_le_mul_left _ hpos
    rw [← mul_assoc]
    exact ht.trans (Nat.mul_le_mul hm
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left hq _) _))
  apply hu.not_gt
  have hv := Nat.pow_lt_pow_left (shrink_lt hR) (Nat.succ_ne_zero h)
  rw [mul_pow] at hv
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (by decide : 0 < 2) (Nat.le_succ h))) hv

def LocalBasisApprox (f : X → Y → Bool) (D : ℕ) : Prop :=
  ∃ (S : Finset X) (T : Finset Y) (b : ℕ),
    Fintype.card X * Fintype.card Y ≤ S.card*T.card*2^D ∧
    b ≤ D ∧ 16*b ≤ (bitMatrix f).rank ∧
    SparseBasisApprox (block f S T) (bitMatrix f).rank b

theorem LocalBasisApprox.drop {D : ℕ} (h : LocalBasisApprox f D) :
    ∃ (S : Finset X) (T : Finset Y),
      Fintype.card X * Fintype.card Y ≤ S.card*T.card*2^(17*D+1) ∧
      (bitMatrix (block f S T)).rank ≤ shrink (bitMatrix f).rank := by
  obtain ⟨S,T,b,hm,hb,hb',hp⟩ := h
  obtain ⟨V,hv,hr⟩ := hp.drop hb'
  rw [Fintype.card_coe] at hv
  refine ⟨S,ambient V,?_,?_⟩
  · rw [stable_ambient_card]
    calc
      _ ≤ S.card*T.card*2^D := hm
      _ ≤ S.card*(2^(16*b+1)*V.card)*2^D :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hv)
      _ = S.card*V.card*2^(16*b+1+D) := by rw [pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  · let c (y : ↥(ambient V)) : ↥V :=
      ⟨(mem_ambient.mp y.property).choose,(mem_ambient.mp y.property).choose_spec.1⟩
    have e (y : ↥(ambient V)) : (c y).val.val = y.val :=
      (mem_ambient.mp y.property).choose_spec.2
    have hw := rank_pullInputs (fun i (j : ↥V) => block f S T i j) id c
    simp only [block,id_eq,e] at hw
    exact hw.trans hr

theorem Stable.no_local_basis (hs : Stable f d a) (hr : 2 ≤ (bitMatrix f).rank)
    (ha : 4*(17*h+2) ≤ a) : ¬ LocalBasisApprox f h := by
  intro h'
  obtain ⟨S,T,hm,hb⟩ := h'.drop
  exact (hs.no_dense_shrink hr ha S T hm).not_ge hb

def PolyLocalBasis : Prop :=
  ∃ A p : ℕ, ∀ (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → Bool), 2 ≤ (bitMatrix f).rank →
      LocalBasisApprox f (A * height (bitMatrix f).rank ^ p)

theorem claim_iff_local_basis : Claim ↔ PolyLocalBasis := by
  constructor
  · intro h
    obtain ⟨A,p,hc⟩ := claim_iff_covers.mp h
    refine ⟨A+1,p,fun X Y _ _ _ _ f hr => ?_⟩
    obtain ⟨S,_,T,_,_,_,hm,c,hh⟩ := large_block_of_two_covers
      (Nat.add_pos_left (Nat.two_pow_pos _) _)
      (hc X Y f false) (hc X Y f true) univ univ
    rw [card_univ,card_univ,← mul_two,← pow_succ,mul_comm _ (S.card*T.card)] at hm
    refine ⟨S,T,0,hm.trans ?_,Nat.zero_le _,by simp,fragile_low_rank (by omega) ?_⟩
    · apply Nat.mul_le_mul_left
      rw [add_mul, one_mul]
      exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (one_le_pow₀ (height_pos _)) _)
    · exact (bit_block_rank (f := f) (b := c) (Subtype.val : ↥S → X)
        (Subtype.val : ↥T → Y) (fun x y => hh _ x.property _ y.property)).trans
        (by cases c <;> decide)
  · rintro ⟨A,p,ha⟩
    apply (claim_iff_stable 0).mpr
    refine ⟨4*(17*A+2),p,fun R X Y _ _ f hr hs => ?_⟩
    by_contra! hn
    let _ := hs.left
    let _ := hs.right
    refine hs.no_local_basis hn ?_ (ha X Y f hn)
    rw [mul_assoc 4,add_mul,mul_assoc 17]
    have hx := Nat.mul_le_mul_left A (Nat.pow_le_pow_left (height_mono hr) p)
    have hy : 1 ≤ height R ^ p := one_le_pow₀ (height_pos _)
    omega

end LogRank
