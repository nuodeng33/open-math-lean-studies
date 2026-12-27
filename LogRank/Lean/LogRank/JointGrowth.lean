module

public import LogRank.MixedProducts
public import LogRank.ExceptionalExact

/-!
One table must pass all the tests in both orientations at once.
This is an equivalence of obstructions. It does not assert existence
of the large table for even one prescribed polynomial scale.
-/

@[expose] public section
set_option autoImplicit false
namespace LogRank

open ProductGrowth
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool} {H h : ℕ}

def Joint (f : X → Y → Bool) (H : ℕ) : Prop :=
  Expanding f H ∧ ¬ Exceptional.Witness f H ∧ ¬ ProductChoice f H

def JointObstructions : Prop :=
  ∀ A p : ℕ, ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y)
    (_ : Nonempty X) (_ : Nonempty Y) (f : X → Y → Bool) (H : ℕ),
    let r := (bitMatrix f).rank
    A*height r^p ≤ H ∧ height r ≤ H ∧ H^8 ≤ r ∧ 2 ≤ r ∧
      Joint f H ∧ Joint (Function.swap f) H

def hardExponent (H : ℕ) := 2^33*H^8

theorem Stable.large_joint (hs : Stable f H (hardExponent H))
    (hr : 2 ≤ (bitMatrix f).rank) (hh : height (bitMatrix f).rank ≤ H) :
    H^8 ≤ (bitMatrix f).rank ∧ Joint f H := by
  let _ := hs.left
  let _ := hs.right
  have hp := (height_pos _).trans_le hh
  have hz : Stable f 0 (hardExponent H) :=
    (stable_zero_iff _ _).mpr hs.rank
  have hb : hardExponent H ≤ (bitMatrix f).rank + 2 :=
    le_of_not_gt fun hl => hr.not_gt (Nat.lt_succ_of_le (Sparse.low_rank hz hl))
  have hk : Exceptional.budget H ≤ (bitMatrix f).rank := by
    have hh' : Exceptional.budget H+2 < hardExponent H := Exceptional.small_budget hp
    omega
  have h₁ : H^8 ≤ (bitMatrix f).rank := by
    unfold hardExponent at hb
    have := pow_pos hp 8
    omega
  have h₂ : 7176*H^6 ≤ hardExponent H :=
    Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hp (by decide))
  have h₃ : 518*H^6 ≤ hardExponent H :=
    (Nat.mul_le_mul_right _ (by decide : 518 ≤ 7176)).trans h₂
  exact ⟨h₁,hs.expanding hr hh h₃,Exceptional.no_witness hs hk hh
    (Exceptional.cost_power hp),(hs.weaken h₂).no_choice hr hh le_rfl⟩

theorem joint_of_failure (hn : ¬ Claim) : JointObstructions := by
  intro A p
  by_contra h
  apply hn
  apply PolyHalf.claim
  refine ⟨3*2^33*(A+1)^9,(p+1)*9+1,fun R => ?_⟩
  let H := (A+1)*height R^(p+1)
  have ht := height_pos R
  have hH : height R ≤ H := by
    unfold H
    rw [pow_succ,← mul_assoc]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) (pow_pos ht _))
  have hA : A*height R^p ≤ H :=
    Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_right ht (Nat.le_succ _))
  have hs : StableRule R H (hardExponent H) := by
    intro X Y _ _ f hf hs
    let _ := hs.left
    let _ := hs.right
    by_contra! hr
    have hx := (height_mono hf).trans hH
    have hu := hs.large_joint hr hx
    have hv := hs.swap.large_joint (by rwa [swap_rank]) (by rwa [swap_rank])
    exact h ⟨X,Y,inferInstance,inferInstance,inferInstance,inferInstance,f,H,
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (height_mono hf) p)).trans hA,
      hx,hu.1,hr,hu.2,hv.2⟩
  intro X Y _ _ f hf
  apply (hs.half _ _ f hf).mono le_rfl
  apply Nat.pow_le_pow_right (by decide)
  have h₁ : 2*H+1 ≤ 3*H := by omega
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₁)).trans ?_
  apply le_of_eq
  unfold hardExponent H
  rw [pow_succ (height R) ((p+1)*9),pow_mul]
  ring

omit [Fintype Y] in
theorem ProductChoice.mono (hp : ProductChoice f h) (hb : h ≤ H) : ProductChoice f H := by
  rcases hp with hs | ⟨K,hk,hK,hs⟩
  · exact Or.inl (hs.mono hb)
  exact Or.inr ⟨K,hk,hK.trans hb,hs.pad hb⟩

theorem not_claim_iff_joint : ¬ Claim ↔ JointObstructions := by
  refine ⟨joint_of_failure,fun hn hc => ?_⟩
  obtain ⟨A,p,h⟩ := claim_iff_product_choice.mp hc
  obtain ⟨X,Y,_,_,_,_,f,H,hb,_,_,hr,hf,hg⟩ := hn A p
  rcases h X Y f hr with hp|hp
  · exact hf.2.2 (hp.mono hb)
  exact hg.2.2 (hp.mono hb)

end LogRank
