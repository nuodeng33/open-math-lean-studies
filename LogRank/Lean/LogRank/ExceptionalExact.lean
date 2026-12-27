module

public import LogRank.ExceptionalPad

/-! Dense restrictions of full original rank suffice in both directions.
In the necessity direction even constant controls suffice. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Exceptional

open ProductGrowth Relations Sparse Finset
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {K n h H a d : ℕ}

theorem Locked.transfer (hl : Locked f K (h+n)) {F : Finset X}
    (hF : Fintype.card X ≤ 2^h * F.card)
    (hr : (bitMatrix (strip f F)).rank = (bitMatrix f).rank) :
    Locked (strip f F) K n := by
  intro U hu ht
  have hm : Fintype.card X ≤ (ambient U).card * 2^(h+n) := by
    rw [stable_ambient_card,pow_add]
    rw [Fintype.card_coe] at hu
    exact (hF.trans (Nat.mul_le_mul_left _ hu)).trans_eq (by ac_rfl)
  apply hl _ hm
  let l (x : ↥(ambient U)) : ↥U :=
    ⟨(mem_ambient.mp x.property).choose,(mem_ambient.mp x.property).choose_spec.1⟩
  have he (x : ↥(ambient U)) : (l x).val.val = x.val := (mem_ambient.mp x.property).choose_spec.2
  have hj := rank_pullInputs (strip (strip f F) U) l id
  simp only [strip,he,id_eq] at hj
  rw [hr] at ht
  exact hj.trans ht

def Witness (f : X → Y → Bool) (H : ℕ) : Prop :=
  ∃ F : Finset X, F.Nonempty ∧ Fintype.card X ≤ 2^H*F.card ∧
    (bitMatrix (strip f F)).rank = (bitMatrix f).rank ∧
    ∃ P : Space ↥F, Encoded P H ∧ 1 ≤ P ∧ ¬ Outside (columns (strip f F)) P H

theorem no_witness (hs : Stable f d a) (hr : budget H ≤ (bitMatrix f).rank)
    (hh : height (bitMatrix f).rank ≤ H)
    (ha : 2*budget H*(H+cost H+1) ≤ a) : ¬ Witness f H := by
  rintro ⟨F,hF,hb,he,P,hp,h₁,hn⟩
  have hp' := (height_pos _).trans_le hh
  have hk : 2 ≤ budget H := by have := budget_bound hp'; omega
  have hl := (locked_of_stable hs (hk.trans hr) (by omega) ha).transfer hb he
  let _ := hF.to_subtype
  exact hn (hl.outside (by rwa [he]) (by rwa [he]) hp h₁)

omit [Fintype Y] in
theorem of_library [Nonempty X] (hr : 2 ≤ (bitMatrix f).rank)
    (hh : 3 ≤ H) (hb : h ≤ H)
    (ht : Library (Thin f (((bitMatrix f).rank+1)/2)) univ (2^h)) :
    Witness f H := by
  obtain ⟨U,hu,hm⟩ := ht.big univ_nonempty
  rw [card_univ] at hm
  have hpos := Nat.pos_of_mul_pos_left ((Fintype.card_pos (α := X)).trans_le hm)
  obtain ⟨F,hf,he,hn⟩ := pad_thin hu hr hh
  exact ⟨F,(card_pos.mp hpos).mono hf,
    hm.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hb) (card_le_card hf)),
    he,1,Encoded.of_dim (dim_one.trans (by omega)),le_rfl,hn⟩

theorem cost_power (hp : 0 < H) :
    2*budget H*(H+cost H+1) ≤ 2^33*H^8 := by
  have hb : H ≤ H^6 := by simpa using Nat.pow_le_pow_right hp (by decide : 1 ≤ 6)
  have hc := Nat.pow_le_pow_right hp (by decide : 2 ≤ 6)
  have hh : H+cost H+1 ≤ 2^25*H^6 := by
    unfold cost budget
    rw [show 64*(64*H^2)^3 = 2^24*H^6 by ring]
    omega
  refine (Nat.mul_le_mul_left _ hh).trans ?_
  unfold budget
  rw [show 2*(64*H^2)*(2^25*H^6) = 2^32*H^8 by ring]
  exact Nat.mul_le_mul_right _ (by decide)

theorem small_budget (hp : 0 < H) : budget H+2 < 2^33*H^8 := by
  have h := Nat.pow_le_pow_right hp (by decide : 2 ≤ 8)
  have h' : 0 < H^2 := pow_pos hp _
  unfold budget
  omega

def UniformFailure : Prop :=
  ∃ A p : ℕ, ∀ (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → Bool),
    let r := (bitMatrix f).rank
    let H := (A+3)*height r^(p+1)
    budget H ≤ r → Witness f H ∨ Witness (Function.swap f) H

theorem uniform_of_claim (h : Claim) : UniformFailure := by
  obtain ⟨A,p,h⟩ := claim_iff_real_menu.mp h
  refine ⟨A,p,fun X Y _ _ _ _ f => ?_⟩
  let r := (bitMatrix f).rank
  let H := (A+3)*height r^(p+1)
  have hh := height_pos r
  have hp : 3 ≤ H := (show 3 ≤ A+3 by omega).trans
    (Nat.le_mul_of_pos_right _ (pow_pos hh _))
  have hb : A*height r^p ≤ H := Nat.mul_le_mul (by omega)
    (Nat.pow_le_pow_right hh (Nat.le_succ _))
  change budget H ≤ r → Witness f H ∨ Witness (Function.swap f) H
  intro hr
  have hbig : 2 ≤ (bitMatrix f).rank :=
    (show 2 ≤ budget H by have := budget_bound (H := H) (by omega); omega).trans hr
  rcases (realMenuMin_zero_iff f _ (Nat.two_pow_pos _)).mp (h X Y f) with ht|ht
  · exact Or.inl (of_library hbig hp hb ht)
  exact Or.inr (of_library (by rw [swap_rank]; exact hbig) hp hb
    (by rw [swap_rank]; exact ht))

theorem UniformFailure.claim (h : UniformFailure) : Claim := by
  obtain ⟨A,p,h⟩ := h
  apply (claim_iff_stable 0).mpr
  refine ⟨2^33*(A+3)^8,(p+1)*8,fun R X Y _ _ f hf hs => ?_⟩
  let _ := hs.left
  let _ := hs.right
  let r := (bitMatrix f).rank
  let H := (A+3)*height r^(p+1)
  have hh : height r ≤ H := by
    unfold H
    rw [pow_succ,← mul_assoc]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (pow_pos (height_pos _) _))
  have hp := (height_pos _).trans_le hh
  have hb : 2^33*H^8 ≤ 2^33*(A+3)^8*height R^((p+1)*8) := by
    unfold H
    rw [mul_pow,← pow_mul,← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (height_mono hf) _)
  by_cases hr : budget H ≤ r
  · have ha := (cost_power hp).trans hb
    rcases h X Y f hr with hw|hw
    · exact (no_witness hs hr hh ha hw).elim
    exact (no_witness hs.swap (by rw [swap_rank]; exact hr)
      (by rw [swap_rank]; exact hh) ha hw).elim
  exact low_rank hs ((lt_of_le_of_lt (Nat.add_le_add_right (le_of_not_ge hr) 2)
    (small_budget hp)).trans_le hb)

theorem claim_iff_exceptional : Claim ↔ UniformFailure :=
  ⟨uniform_of_claim,UniformFailure.claim⟩

end LogRank.Exceptional
