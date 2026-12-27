module

public import LogRank.HilbertPatch

/-! The degree, the orientation and the retained rectangle can
change at every restriction. No power bound for the other side
is needed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Correlation

open Finset LogRank.Positive
variable {X Y I J : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {l B j t R : ℕ}

def Power (f : X → Y → Bool) (j : ℕ) : Prop :=
  ∃ l B : ℕ, 0 < l ∧ 0 < B ∧ B*l ≤ 2^j ∧ hilbert f l ≤ B^(l*2)

def Local (f : X → Y → Bool) (j : ℕ) : Prop :=
  ∃ (S : Finset X) (T : Finset Y),
    Fintype.card X*Fintype.card Y ≤ 2^(2^j)*(S.card*T.card) ∧
      (Power (block f S T) j ∨ Power (Function.swap (block f S T)) j)

def All (f : X → Y → Bool) (j : ℕ) : Prop :=
  ∀ (U V : Type) [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
    (l : U → X) (r : V → Y), Local (fun u v => f (l u) (r v)) j

omit [Fintype X] [Fintype Y] in
theorem All.pull (h : All f j) (l : I → X) (r : J → Y) :
    All (fun i k => f (l i) (r k)) j :=
  fun _ _ _ _ _ _ u v => h _ _ (l ∘ u) (r ∘ v)

omit [Fintype X] [Fintype Y] in
theorem All.swap (h : All f j) : All (Function.swap f) j := by
  intro U V _ _ _ _ l r
  obtain ⟨S,T,ha,he⟩ := h _ _ r l
  exact ⟨T,S,by rwa [Nat.mul_comm (Fintype.card U),Nat.mul_comm T.card],he.symm⟩

omit [Fintype Y] in
theorem Power.all (h : Power f j) : All f j := by
  obtain ⟨l,B,hl,hb,hu,hf⟩ := h
  intro U V _ _ _ _ u v
  refine ⟨univ,univ,?_,Or.inl ⟨l,B,hl,hb,hu,?_⟩⟩
  · rw [card_univ,card_univ]
    exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  exact (hilbert_pull (f := f) (u ∘ (Subtype.val : ↥(univ : Finset U) → U))
    (v ∘ (Subtype.val : ↥(univ : Finset V) → V)) l).trans hf

theorem Power.patch [Nonempty X] [Nonempty Y] (h : Power f j)
    (hr : (bitMatrix f).rank ≤ R) (hc : R ≤ 4^(j+t)+1) :
    SignTest.Patch f R (price j t) := by
  obtain ⟨l,B,hl,hb,hu,hf⟩ := h
  exact initial hb hl hf hu hr hc

theorem Local.patch [Nonempty X] [Nonempty Y] (h : Local f j)
    (hr : (bitMatrix f).rank ≤ R) (hc : R ≤ 4^(j+t)+1) :
    SignTest.Patch f R (2^j + price j t) := by
  obtain ⟨A,D,ha,he⟩ := h
  have hp := Nat.pos_of_mul_pos_left
    ((Nat.mul_pos Fintype.card_pos Fintype.card_pos).trans_le ha)
  let _ := (card_pos.mp (Nat.pos_of_mul_pos_right hp)).to_subtype
  let _ := (card_pos.mp (Nat.pos_of_mul_pos_left hp)).to_subtype
  have hk : (bitMatrix (block f A D)).rank ≤ R :=
    (rank_pullInputs f (Subtype.val : ↥A → X) (Subtype.val : ↥D → Y)).trans hr
  apply lift _ ha
  rcases he with h₁|h₁
  · exact h₁.patch hk hc
  exact swapped (h₁.patch ((swap_rank _).trans_le hk) hc)

end LogRank.Correlation
