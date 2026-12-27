module

public import LogRank.StableTiles
public import LogRank.CriterionHalf

/-! An exact obstruction formulation. For any fixed feature degree,
the log-rank conjecture is equivalent to excluding stable tables
of rank at least two at some uniform polylogarithmic exponent.
Only the equivalence is proved. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank

variable {X Y : Type} {S : Finset X} {T : Finset Y} {R d a : ℕ}

/-- A statement purely about finite tables and the three ranks. -/
def StableRule (R d a : ℕ) : Prop :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
    (bitMatrix f).rank ≤ R → Stable f d a → (bitMatrix f).rank ≤ 1

def PolyStable (d : ℕ) : Prop :=
  ∃ A p : ℕ, ∀ R : ℕ, StableRule R d (A * height R ^ p)

private theorem ambient_sub (A : Finset ↥S) : ambient A ⊆ S := by
  intro x hx
  obtain ⟨z,_,rfl⟩ := mem_ambient.mp hx
  exact z.property

private theorem ambient_rank (f : X → Y → Bool) (A : Finset ↥S) (B : Finset ↥T) :
    (bitMatrix (block f (ambient A) (ambient B))).rank ≤
      (bitMatrix (block (block f S T) A B)).rank := by
  have ha (x : ↥(ambient A)) : ∃ z : ↥A, z.val.val = x.val := by
    obtain ⟨z,hz,he⟩ := mem_ambient.mp x.property
    exact ⟨⟨z,hz⟩,he⟩
  have hb (x : ↥(ambient B)) : ∃ z : ↥B, z.val.val = x.val := by
    obtain ⟨z,hz,he⟩ := mem_ambient.mp x.property
    exact ⟨⟨z,hz⟩,he⟩
  choose l hl using ha
  choose r hr using hb
  have h := rank_pullInputs (block (block f S T) A B) l r
  simp only [block,hl,hr] at h
  exact h

/-- Absence of high-rank stable blocks gives a large, rank-at-most-one
subtable of each restriction. -/
theorem StableRule.extract [Fintype X] [Fintype Y] (h : StableRule R d a)
    (f : X → Y → Bool) (hf : (bitMatrix f).rank ≤ R) (S : Finset X) (T : Finset Y) :
    ∃ U ⊆ S, ∃ V ⊆ T,
      S.card ≤ 2^(height R * (a*(2*d+1))) * U.card ∧
      T.card ≤ 2^(height R * (a*(2*d+1))) * V.card ∧
      (bitMatrix (block f U V)).rank ≤ 1 := by
  by_cases hs : S.Nonempty
  · by_cases ht : T.Nonempty
    · let _ := hs.to_subtype
      let _ := ht.to_subtype
      let g := block f S T
      have hg : (bitMatrix g).rank ≤ R :=
        (rank_pullInputs f (Subtype.val : ↥S → X) (Subtype.val : ↥T → Y)).trans hf
      obtain ⟨A,B,_,_,hz,hx,hy⟩ := stable_sides g d a
      have hh := h _ _ _ ((rank_pullInputs g (Subtype.val : ↥A → ↥S)
        (Subtype.val : ↥B → ↥T)).trans hg) hz
      have hpow : ((bitMatrix g).rank + 1)^(a*(2*d+1)) ≤ 2^(height R * (a*(2*d+1))) := by
        rw [pow_mul 2]
        exact Nat.pow_le_pow_left ((Nat.succ_le_succ hg).trans (lt_two_height R)) _
      refine ⟨ambient A,ambient_sub _,ambient B,ambient_sub _,?_,?_,(ambient_rank f A B).trans hh⟩
      · rw [stable_ambient_card,Nat.mul_comm]
        rw [Fintype.card_coe] at hx
        exact hx.trans (Nat.mul_le_mul_left _ hpow)
      rw [stable_ambient_card,Nat.mul_comm]
      rw [Fintype.card_coe] at hy
      exact hy.trans (Nat.mul_le_mul_left _ hpow)
    refine ⟨S,le_rfl,T,le_rfl,Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _),
      Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _),?_⟩
    exact rank_constant _ (b := 0) fun _ j => (ht ⟨j.val,j.property⟩).elim
  refine ⟨S,le_rfl,T,le_rfl,Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _),
    Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _),?_⟩
  exact rank_constant _ (b := 0) fun i _ => (hs ⟨i.val,i.property⟩).elim

theorem StableRule.half (h : StableRule R d a) :
    HalfRule R (height R * (a*(2*d+1))) := by
  intro X Y _ _ f hf
  exact direction_of_rank_blocks (h.extract f hf)

theorem PolyStable.claim (h : PolyStable d) : Claim := by
  obtain ⟨A,p,h⟩ := h
  apply PolyHalf.claim
  refine ⟨A*(2*d+1),p+1,fun R => ?_⟩
  rw [show A*(2*d+1)*height R^(p+1) =
    height R * ((A*height R^p)*(2*d+1)) by ring]
  exact (h R).half

theorem claim_iff_stable (d : ℕ) : Claim ↔ PolyStable d := by
  refine ⟨fun h => ?_,PolyStable.claim⟩
  obtain ⟨A,p,h⟩ := claim_iff_covers.mp h
  refine ⟨A+(4*d+2),p,fun R X Y _ _ f hf hs => ?_⟩
  let _ := hs.left
  let _ := hs.right
  have hp := patch_of_covers (h _ _ f false) (h _ _ f true) d
  have h₁ : 1 ≤ height R ^ p := one_le_pow₀ (height_pos R)
  have h₂ := Nat.mul_le_mul_left A (Nat.pow_le_pow_left (height_mono hf) p)
  have h₃ := Nat.le_mul_of_pos_right (4*d+2) h₁
  apply hs.rank_le_one_of_patch _ _ hp
  · rw [Nat.add_mul]
    omega
  rw [← mul_two,← pow_succ]
  apply Nat.pow_lt_pow_right (by decide : 1 < 2)
  rw [Nat.add_mul]
  omega

theorem stable_iff_menus (d : ℕ) : PolyStable d ↔ PolyMenus :=
  (claim_iff_stable d).symm.trans claim_iff_menus

end LogRank
