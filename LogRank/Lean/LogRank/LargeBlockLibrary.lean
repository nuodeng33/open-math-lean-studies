module

public import LogRank.LargeBlock

/-! When the input comes with explicit rectangle covers, the
full product property permits a direct choice of a library of
strips. This avoids the logarithmic cost of converting arbitrary
hereditary density guarantees to a library. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank

variable {X Y : Type} {f : X → Y → Bool} {n m q d h : ℕ}

theorem library_of_rectangles {P : Finset X → Prop} {Q : Finset Y → Prop}
    {S : Finset X} {T : Finset Y} {I : Type} [Fintype I]
    (A : I → Finset X) (B : I → Finset Y)
    (h : ∀ x ∈ S, ∀ y ∈ T, ∃ i, x ∈ A i ∧ y ∈ B i)
    (step : ∀ i, P (A i) ∨ Q (B i)) :
    Library P S (Fintype.card I) ∨ Library Q T (Fintype.card I) := by
  classical
  by_cases hx : ∀ x ∈ S, ∃ i, P (A i) ∧ x ∈ A i
  · left
    let L := Finset.univ.filter fun i => P (A i)
    refine ⟨L.image A,Finset.card_image_le.trans (Finset.card_le_univ _),?_,?_⟩
    · intro U hU
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hU
      exact (Finset.mem_filter.mp hi).2
    intro x hx'
    obtain ⟨i,hi,hix⟩ := hx x hx'
    exact ⟨A i,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩),hix⟩
  right
  push Not at hx
  obtain ⟨x,hx,hbad⟩ := hx
  let R := Finset.univ.filter fun i => Q (B i)
  refine ⟨R.image B,Finset.card_image_le.trans (Finset.card_le_univ _),?_,?_⟩
  · intro V hV
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hV
    exact (Finset.mem_filter.mp hi).2
  intro y hy
  obtain ⟨i,hi,hj⟩ := h x hx y hy
  have hq := (step i).resolve_left (fun hh => hbad i hh hi)
  exact ⟨B i,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩),hj⟩

theorem library_of_covers {P : Finset X → Prop} {Q : Finset Y → Prop}
    (h₀ : Covers f false n) (h₁ : Covers f true m)
    (S : Finset X) (T : Finset Y)
    (step : ∀ (U : Finset X) (V : Finset Y) (b : Bool),
      (∀ x ∈ U, ∀ y ∈ V, f x y = b) → P U ∨ Q V) :
    Library P S (n+m) ∨ Library Q T (n+m) := by
  obtain ⟨A,B,_,hm,hc⟩ := rectangles_of_covers h₀ h₁ S T
  have he : Fintype.card (Fin n ⊕ Fin m) = n+m := by simp
  rw [← he]
  apply library_of_rectangles A B hc
  intro i
  obtain ⟨b,hb⟩ := hm i
  exact step _ _ b hb

variable [Fintype X] [Fintype Y]

theorem thin_library_of_covers (h₀ : Covers f false n) (h₁ : Covers f true m) :
    Library (Thin f (((bitMatrix f).rank+1)/2)) Finset.univ (n+m) ∨
      Library (Thin (Function.swap f) (((bitMatrix f).rank+1)/2)) Finset.univ (n+m) := by
  refine library_of_covers h₀ h₁ _ _ (fun U V b hb => thin_of_rank_block U V ?_)
  exact (bit_block_rank (f := f) (b := b) (Subtype.val : ↥U → X)
    (Subtype.val : ↥V → Y) (fun i j => hb _ i.property _ j.property)).trans
      (by cases b <;> decide)

theorem balanced_library_of_covers (h₀ : Covers f false n) (h₁ : Covers f true m) :
    Library (BalancedThin f (balancedRank f/2)) Finset.univ (n+m) ∨
      Library (BalancedThin (Function.swap f) (balancedRank f/2)) Finset.univ (n+m) :=
  library_of_covers h₀ h₁ _ _ (fun U V _ hb => balanced_of_mono U V hb)

/-- The initial message costs at most h bits, even when the number
of distinct input values is much larger than the cover sizes. -/
theorem computes_strip_of_covers (h₀ : Covers f false n) (h₁ : Covers f true m)
    (size : n+m ≤ 2^h)
    (step : ∀ (U V : Type) [Fintype U] [Fintype V] (g : U → V → Bool),
      (bitMatrix g).rank ≤ ((bitMatrix f).rank+1)/2 → Computes g d) :
    Computes f (h+d) := by
  rcases thin_library_of_covers h₀ h₁ with hl | hr
  · exact hl.compute size f (fun _ ht => step _ _ _ ht)
  exact (hr.compute size (Function.swap f) (fun _ ht => step _ _ _ ht)).swap

theorem computes_balanced_strip_of_covers (h₀ : Covers f false n) (h₁ : Covers f true m)
    (size : n+m ≤ 2^h)
    (step : ∀ (U V : Type) [Fintype U] [Fintype V] (g : U → V → Bool),
      balancedRank g ≤ balancedRank f/2 → Computes g d) :
    Computes f (h+d) := by
  rcases balanced_library_of_covers h₀ h₁ with hl | hr
  · exact hl.compute size f (fun _ ht => step _ _ _ ht)
  exact (hr.compute size (Function.swap f) (fun _ ht => step _ _ _ ht)).swap

private theorem swap_cover {A B : Type} {g : A → B → Bool} {b : Bool}
    (h : Covers g b n) : Covers (Function.swap g) b n := by
  obtain ⟨L,R,he⟩ := h
  exact ⟨R,L,fun y x => (he x y).trans (exists_congr fun _ => and_comm)⟩

/-- At each stage the players can reuse the original covers by
restriction. The recursion stops at balanced rank zero. -/
theorem computes_cover_rank (h₀ : Covers f false n) (h₁ : Covers f true m)
    (size : n+m ≤ 2^h) {t : ℕ} (ht : balancedRank f < 2^t) :
    Computes f (h*t) := by
  induction t generalizing X Y with
  | zero =>
    rw [pow_zero] at ht
    obtain ⟨b,hb⟩ := (balancedRank_zero f).mp (by omega)
    exact ⟨.leaf b,funext fun x => funext fun y => (hb x y).symm,Nat.zero_le _⟩
  | succ t ih =>
    rw [pow_succ] at ht
    rw [Nat.mul_succ,Nat.add_comm]
    rcases balanced_library_of_covers h₀ h₁ with hl | hr
    · refine hl.compute size f (fun U hu => ?_)
      have hh : balancedRank (strip f U) ≤ balancedRank f / 2 := hu
      exact ih (f := strip f U) (h₀.pullInputs Subtype.val id) (h₁.pullInputs Subtype.val id)
        (by omega)
    apply Computes.swap (f := Function.swap f)
    refine hr.compute size (Function.swap f) (fun V hv => ?_)
    have hh : balancedRank (strip (Function.swap f) V) ≤ balancedRank f / 2 := hv
    exact ih (f := strip (Function.swap f) V) ((swap_cover h₀).pullInputs Subtype.val id)
      ((swap_cover h₁).pullInputs Subtype.val id) (by omega)

theorem computes_cover_height (h₀ : Covers f false n) (h₁ : Covers f true m)
    (size : n+m ≤ 2^h) : Computes f (h*(height (bitMatrix f).rank+1)) := by
  apply computes_cover_rank h₀ h₁ size
  rw [pow_succ]
  have hh := lt_two_height (bitMatrix f).rank
  have hb := balancedRank_le f
  omega

end LogRank
