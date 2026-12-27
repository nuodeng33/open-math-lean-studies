module

public import LogRank.Strips
public import LogRank.RankDropBalanced

/-! A two-colour cover supplies large monochromatic rectangles on
every pair of subsets. The low-rank side is measured against the
entire opposite input set. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank

variable {X Y : Type} {f : X → Y → Bool} {k n m : ℕ}

theorem rectangles_of_covers (h₀ : Covers f false n) (h₁ : Covers f true m)
    (S : Finset X) (T : Finset Y) :
    ∃ (A : Fin n ⊕ Fin m → Finset X) (B : Fin n ⊕ Fin m → Finset Y),
      (∀ i, A i ⊆ S ∧ B i ⊆ T) ∧
      (∀ i, ∃ b : Bool, ∀ x ∈ A i, ∀ y ∈ B i, f x y = b) ∧
      ∀ x ∈ S, ∀ y ∈ T, ∃ i, x ∈ A i ∧ y ∈ B i := by
  classical
  obtain ⟨A₀,B₀,h₀⟩ := h₀
  obtain ⟨A₁,B₁,h₁⟩ := h₁
  let A := Sum.elim A₀ A₁
  let B := Sum.elim B₀ B₁
  refine ⟨fun i => S.filter (· ∈ A i),fun i => T.filter (· ∈ B i),
    fun _ => ⟨Finset.filter_subset _ _,Finset.filter_subset _ _⟩,?_,?_⟩
  · rintro (i|i)
    · exact ⟨false,fun x hx y hy => (h₀ x y).mpr
        ⟨i,(Finset.mem_filter.mp hx).2,(Finset.mem_filter.mp hy).2⟩⟩
    · exact ⟨true,fun x hx y hy => (h₁ x y).mpr
        ⟨i,(Finset.mem_filter.mp hx).2,(Finset.mem_filter.mp hy).2⟩⟩
  intro x hx y hy
  cases hh : f x y with
  | false =>
    obtain ⟨i,hi,hj⟩ := (h₀ x y).mp hh
    exact ⟨.inl i,Finset.mem_filter.mpr ⟨hx,hi⟩,Finset.mem_filter.mpr ⟨hy,hj⟩⟩
  | true =>
    obtain ⟨i,hi,hj⟩ := (h₁ x y).mp hh
    exact ⟨.inr i,Finset.mem_filter.mpr ⟨hx,hi⟩,Finset.mem_filter.mpr ⟨hy,hj⟩⟩

/-- The maximum-area intersection certifies both side bounds at once.
An empty input side permits using the entire product. -/
theorem large_block_of_two_covers (hk : 0 < n+m)
    (h₀ : Covers f false n) (h₁ : Covers f true m) (S : Finset X) (T : Finset Y) :
    ∃ U ⊆ S, ∃ V ⊆ T, S.card ≤ (n+m)*U.card ∧ T.card ≤ (n+m)*V.card ∧
      S.card*T.card ≤ (n+m)*(U.card*V.card) ∧
      ∃ b : Bool, ∀ x ∈ U, ∀ y ∈ V, f x y = b := by
  classical
  by_cases hs : S.Nonempty
  · by_cases ht : T.Nonempty
    · obtain ⟨A,B,sub,mono,cov⟩ := rectangles_of_covers h₀ h₁ S T
      let L := Finset.univ (α := Fin n ⊕ Fin m)
      let R i := A i ×ˢ B i
      have hL : L.card = n+m := by simp [L]
      obtain ⟨i,_,hi⟩ := L.exists_max_image (fun i => (R i).card)
        (Finset.card_pos.mp (hL.symm ▸ hk))
      have hh : S ×ˢ T ⊆ L.biUnion R := by
        intro p hp
        obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
        obtain ⟨a,ha,hb⟩ := cov _ hx _ hy
        exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,Finset.mem_product.mpr ⟨ha,hb⟩⟩
      have hw := (Finset.card_le_card hh).trans
        (Finset.card_biUnion_le_card_mul L R (R i).card hi)
      unfold R at hw
      rw [hL,Finset.card_product,Finset.card_product] at hw
      refine ⟨A i,(sub i).1,B i,(sub i).2,?_,?_,hw,mono i⟩
      · apply Nat.le_of_mul_le_mul_right _ (Finset.card_pos.mpr ht)
        rw [Nat.mul_assoc]
        exact hw.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Finset.card_le_card (sub i).2)))
      apply Nat.le_of_mul_le_mul_left _ (Finset.card_pos.mpr hs)
      rw [mul_left_comm]
      exact hw.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Finset.card_le_card (sub i).1)))
    exact ⟨S,le_rfl,T,le_rfl,Nat.le_mul_of_pos_left _ hk,Nat.le_mul_of_pos_left _ hk,
      Nat.le_mul_of_pos_left _ hk,false,fun _ _ y hy => (ht ⟨y,hy⟩).elim⟩
  exact ⟨S,le_rfl,T,le_rfl,Nat.le_mul_of_pos_left _ hk,Nat.le_mul_of_pos_left _ hk,
    Nat.le_mul_of_pos_left _ hk,false,fun x hx => (hs ⟨x,hx⟩).elim⟩

theorem large_block_of_covers (hk : 0 < k) (h₀ : Covers f false k) (h₁ : Covers f true k)
    (S : Finset X) (T : Finset Y) :
    ∃ U ⊆ S, ∃ V ⊆ T, S.card ≤ (k+k)*U.card ∧ T.card ≤ (k+k)*V.card ∧
      ∃ b : Bool, ∀ x ∈ U, ∀ y ∈ V, f x y = b := by
  obtain ⟨U,hu,V,hv,hx,hy,_,hm⟩ := large_block_of_two_covers (Nat.add_pos_left hk _) h₀ h₁ S T
  exact ⟨U,hu,V,hv,hx,hy,hm⟩

/-- If each pair of subfamilies has a dense witness on one of its
two sides, one fixed side has witnesses on every subfamily. -/
theorem extracts_or_of_pairs {P : Finset X → Prop} {Q : Finset Y → Prop}
    (h : ∀ S T, (∃ U ⊆ S, S.card ≤ k*U.card ∧ P U) ∨
      (∃ V ⊆ T, T.card ≤ k*V.card ∧ Q V)) :
    Extracts P k ∨ Extracts Q k := by
  by_cases hp : Extracts P k
  · exact Or.inl hp
  unfold Extracts at hp
  obtain ⟨S,hS⟩ := not_forall.mp hp
  exact Or.inr (fun T => (h S T).resolve_left hS)

/-- The geometry of the extracted rectangles is independent of
the predicates on the two full strips. -/
theorem extracts_of_blocks {P : Finset X → Prop} {Q : Finset Y → Prop}
    {B : Finset X → Finset Y → Prop}
    (blocks : ∀ S T, ∃ U ⊆ S, ∃ V ⊆ T,
      S.card ≤ k*U.card ∧ T.card ≤ k*V.card ∧ B U V)
    (step : ∀ U V, B U V → P U ∨ Q V) :
    Extracts P k ∨ Extracts Q k := by
  apply extracts_or_of_pairs
  intro S T
  obtain ⟨U,hu,V,hv,hx,hy,hb⟩ := blocks S T
  rcases step U V hb with h | h
  · exact Or.inl ⟨U,hu,hx,h⟩
  exact Or.inr ⟨V,hv,hy,h⟩

variable [Fintype X] [Fintype Y]

/-- The original row and column strips retain all opposite inputs
even when the block was selected in a much smaller submatrix. -/
theorem thin_of_rank_block {s : ℕ} (U : Finset X) (V : Finset Y)
    (h : (bitMatrix (fun x : ↥U => fun y : ↥V => f x y)).rank ≤ s) :
    Thin f (((bitMatrix f).rank+s)/2) U ∨
      Thin (Function.swap f) (((bitMatrix f).rank+s)/2) V := by
  let g := fun x : ↥U => fun y : ↥V => f x y
  have hh : (bitMatrix (Function.swap g)).rank ≤ s := (swap_rank g).trans_le h
  rw [← swap_rank f]
  rcases rank_cross_half (bitMatrix (Function.swap f)) (Subtype.val : ↥V → Y)
      (Subtype.val : ↥U → X) hh with hr | hl
  · exact Or.inr hr
  left
  unfold Thin
  rw [← swap_rank (strip f U)]
  exact hl

theorem direction_of_rank_blocks {s : ℕ}
    (blocks : ∀ (S : Finset X) (T : Finset Y), ∃ U ⊆ S, ∃ V ⊆ T,
      S.card ≤ k*U.card ∧ T.card ≤ k*V.card ∧
      (bitMatrix (fun x : ↥U => fun y : ↥V => f x y)).rank ≤ s) :
    Direction f (((bitMatrix f).rank+s)/2) k :=
  extracts_of_blocks (B := fun U V => (bitMatrix
    (fun x : ↥U => fun y : ↥V => f x y)).rank ≤ s) blocks (thin_of_rank_block (f := f))

theorem direction_of_mono_blocks
    (blocks : ∀ (S : Finset X) (T : Finset Y), ∃ U ⊆ S, ∃ V ⊆ T,
      S.card ≤ k*U.card ∧ T.card ≤ k*V.card ∧
      ∃ b : Bool, ∀ x ∈ U, ∀ y ∈ V, f x y = b) :
    Direction f (((bitMatrix f).rank+1)/2) k := by
  apply direction_of_rank_blocks
  intro S T
  obtain ⟨U,hu,V,hv,hx,hy,b,hb⟩ := blocks S T
  refine ⟨U,hu,V,hv,hx,hy,?_⟩
  exact (bit_block_rank (f := f) (b := b) (Subtype.val : ↥U → X)
    (Subtype.val : ↥V → Y) (fun i j => hb _ i.property _ j.property)).trans
      (by cases b <;> decide)

theorem direction_of_covers (hk : 0 < k) (h₀ : Covers f false k) (h₁ : Covers f true k) :
    Direction f (((bitMatrix f).rank+1)/2) (k+k) :=
  direction_of_mono_blocks (large_block_of_covers hk h₀ h₁)

theorem balancedRank_swap (f : X → Y → Bool) : balancedRank (Function.swap f) = balancedRank f := by
  unfold balancedRank
  rw [swap_rank f,show flipBits (Function.swap f) = Function.swap (flipBits f) from rfl,
    swap_rank (flipBits f)]

def BalancedThin (f : X → Y → Bool) (q : ℕ) (s : Finset X) : Prop :=
  balancedRank (strip f s) ≤ q

def BalancedDirection (f : X → Y → Bool) (q k : ℕ) : Prop :=
  Extracts (BalancedThin f q) k ∨ Extracts (BalancedThin (Function.swap f) q) k

theorem balanced_of_mono (U : Finset X) (V : Finset Y) {b : Bool}
    (h : ∀ x ∈ U, ∀ y ∈ V, f x y = b) :
    BalancedThin f (balancedRank f/2) U ∨
      BalancedThin (Function.swap f) (balancedRank f/2) V := by
  rw [← balancedRank_swap f]
  rcases balancedRank_drop (f := Function.swap f) (b := b)
      (Subtype.val : ↥V → Y) (Subtype.val : ↥U → X)
      (fun i j => h _ j.property _ i.property) with hr | hl
  · exact Or.inr hr
  left
  unfold BalancedThin
  rw [← balancedRank_swap (strip f U)]
  exact hl

theorem balanced_direction_of_mono_blocks
    (blocks : ∀ (S : Finset X) (T : Finset Y), ∃ U ⊆ S, ∃ V ⊆ T,
      S.card ≤ k*U.card ∧ T.card ≤ k*V.card ∧
      ∃ b : Bool, ∀ x ∈ U, ∀ y ∈ V, f x y = b) :
    BalancedDirection f (balancedRank f/2) k := by
  refine extracts_of_blocks (B := fun U V => ∃ b : Bool, ∀ x ∈ U, ∀ y ∈ V, f x y = b)
    blocks ?_
  rintro U V ⟨b,hb⟩
  exact balanced_of_mono U V hb

theorem balanced_direction_of_covers (hk : 0 < k) (h₀ : Covers f false k) (h₁ : Covers f true k) :
    BalancedDirection f (balancedRank f/2) (k+k) :=
  balanced_direction_of_mono_blocks (large_block_of_covers hk h₀ h₁)

theorem BalancedDirection.compute {q h d t : ℕ}
    (hs : BalancedDirection f q k) (hk : 0 < k)
    (hx : Fintype.card X < 2 ^ t) (hy : Fintype.card Y < 2 ^ t) (hb : k * t ≤ 2 ^ h)
    (step : ∀ (U V : Type) [Fintype U] [Fintype V] (g : U → V → Bool),
      balancedRank g ≤ q → Computes g d) :
    Computes f (h+d) := by
  rcases hs with hl | hr
  · exact hl.compute hk hx hb f (fun s hthin => step _ _ _ hthin)
  exact (hr.compute hk hy hb (Function.swap f) (fun s hthin => step _ _ _ hthin)).swap

end LogRank
