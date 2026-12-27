module

public import LogRank.RelationSeed

/-!
A criterion in terms of multiplication by a seed of real functions.
The protocol-to-seed direction uses only the line through the indicator
of one large strip. The reverse proof applies to the entire class
of parameterized seeds. It also permits the different small-growth
criterion on any subset of instances.
-/

@[expose] public section
set_option autoImplicit false
namespace LogRank

open ProductGrowth
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {R H h : ℕ}

def ProductChoice (f : X → Y → Bool) (H : ℕ) : Prop :=
  SeedDrop f H ∨ ∃ K : ℕ, 0 < K ∧ K ≤ H ∧ SmallProduct f (bitMatrix f).rank H K

theorem Stable.no_choice (hs : Stable f H (7176*H^6)) (hr : 2 ≤ (bitMatrix f).rank)
    (hH : height (bitMatrix f).rank ≤ H) (hb : h ≤ H) :
    ¬ ProductChoice f h := by
  have hp := (height_pos _).trans_le hH
  rintro (hd | ⟨K,hK,hk,hw⟩)
  · exact (hs.no_seed hr hH (Nat.mul_le_mul (by decide)
      (Nat.pow_le_pow_right hp (by decide)))) (hd.mono hb)
  exact no_small_product le_rfl hr hH hb hK (hk.trans hb) hs hw

def PolyChoice : Prop :=
  ∃ A p : ℕ, ∀ (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → Bool), 2 ≤ (bitMatrix f).rank →
    let h := A*height (bitMatrix f).rank^p
    ProductChoice f h ∨ ProductChoice (Function.swap f) h

def PolyRelations : Prop :=
  ∃ A p : ℕ, ∀ (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → Bool), 2 ≤ (bitMatrix f).rank →
    let h := A*height (bitMatrix f).rank^p
    SeedDrop f h ∨ SeedDrop (Function.swap f) h

theorem Claim.relations (hc : Claim) : PolyRelations := by
  obtain ⟨A,p,h⟩ := claim_iff_real_menu.mp hc
  refine ⟨A+3,p,fun X Y _ _ _ _ f hr => ?_⟩
  have hp : 1 ≤ height (bitMatrix f).rank ^ p := one_le_pow₀ (height_pos _)
  have hh : 3 ≤ (A+3)*height (bitMatrix f).rank^p := by rw [add_mul]; omega
  have hb := Nat.mul_le_mul_right (height (bitMatrix f).rank^p) (Nat.le_add_right A 3)
  rcases (realMenuMin_zero_iff f _ (Nat.two_pow_pos _)).mp (h X Y f) with ht|ht
  · exact Or.inl (seed_of_library hr hh hb ht)
  exact Or.inr (seed_of_library (by rw [swap_rank]; exact hr) hh hb
    (by rw [swap_rank]; exact ht))

theorem PolyRelations.choice (hc : PolyRelations) : PolyChoice := by
  obtain ⟨A,p,h⟩ := hc
  exact ⟨A,p,fun X Y _ _ _ _ f hr => (h X Y f hr).imp Or.inl Or.inl⟩

theorem PolyChoice.stable {A p : ℕ} (h : ∀ (X Y : Type) [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (f : X → Y → Bool), 2 ≤ (bitMatrix f).rank →
      let h := A*height (bitMatrix f).rank^p
      ProductChoice f h ∨ ProductChoice (Function.swap f) h)
    (hH : height R ≤ H) (hA : A*height R^p ≤ H) : StableRule R H (7176*H^6) := by
  intro X Y _ _ f hf hs
  let _ := hs.left
  let _ := hs.right
  by_contra! hr
  have hb := (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (height_mono hf) p)).trans hA
  have he := (height_mono hf).trans hH
  rcases h X Y f hr with hw|hw
  · exact hs.no_choice hr he hb hw
  exact hs.swap.no_choice (by rw [swap_rank]; exact hr) (by rw [swap_rank]; exact he) hb hw

theorem PolyChoice.claim (h : PolyChoice) : Claim := by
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
  have hh := (PolyChoice.stable h hH hA).half
  intro X Y _ _ f hf
  apply (hh _ _ f hf).mono le_rfl
  apply Nat.pow_le_pow_right (by decide)
  have h1 : 2*H+1 ≤ 3*H := by omega
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)).trans ?_
  apply le_of_eq
  unfold H
  rw [pow_succ (height R) ((p+1)*7),pow_mul]
  ring

theorem claim_iff_relations : Claim ↔ PolyRelations :=
  ⟨Claim.relations,fun h => h.choice.claim⟩

theorem claim_iff_product_choice : Claim ↔ PolyChoice :=
  ⟨fun h => h.relations.choice,PolyChoice.claim⟩

end LogRank
