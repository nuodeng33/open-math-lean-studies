module

public import LogRank.RankDrop

/-! A colour-symmetric rank parameter for rectangles. It vanishes
exactly on constant tables and halves along one of the two strips
through each monochromatic block, with no additive overhead. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank

open Module

variable {X Y U V : Type}

def flipBits (f : X → Y → Bool) (x : X) (y : Y) := !(f x y)

/-- The sum of both colour ranks, less the common constant term. -/
def balancedRank (f : X → Y → Bool) :=
  (bitMatrix f).rank + (bitMatrix (flipBits f)).rank - 1

theorem flipBits_flip (f : X → Y → Bool) : flipBits (flipBits f) = f := by
  funext x y
  simp [flipBits]

theorem balancedRank_flip (f : X → Y → Bool) : balancedRank (flipBits f) = balancedRank f := by
  rw [balancedRank,balancedRank,flipBits_flip,Nat.add_comm]

variable [Finite X]

theorem flip_rank_le (f : X → Y → Bool) :
    (bitMatrix (flipBits f)).rank ≤ (bitMatrix f).rank + 1 := by
  let _ := Fintype.ofFinite X
  let W := Submodule.span ℝ (Set.range (bitMatrix f).col)
  let T := Submodule.span ℝ ({fun _ : X => (1:ℝ)} : Set (X → ℝ))
  have hs : Submodule.span ℝ (Set.range (bitMatrix (flipBits f)).col) ≤ W ⊔ T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    have hm : (bitMatrix f).col y ∈ W := Submodule.subset_span (Set.mem_range_self _)
    have ht : (fun _ : X => (1:ℝ)) ∈ T := Submodule.subset_span (Set.mem_singleton _)
    have he : (bitMatrix (flipBits f)).col y = (fun _ : X => (1:ℝ)) - (bitMatrix f).col y := by
      funext x
      change bitMatrix (flipBits f) x y = 1 - bitMatrix f x y
      cases h : f x y <;> simp [flipBits,h]
    rw [he]
    exact Submodule.sub_mem _ (Submodule.mem_sup_right ht) (Submodule.mem_sup_left hm)
  have ht : finrank ℝ T ≤ 1 := by
    simpa [T] using finrank_span_le_card (R := ℝ) ({fun _ : X => (1:ℝ)} : Set (X → ℝ))
  have hw : finrank ℝ W = (bitMatrix f).rank := Matrix.finrank_span_range_col _
  have h := Submodule.finrank_mono hs
  rw [Matrix.finrank_span_range_col] at h
  have hh := W.finrank_sup_add_finrank_inf_eq T
  omega

theorem balancedRank_le (f : X → Y → Bool) : balancedRank f ≤ 2*(bitMatrix f).rank := by
  unfold balancedRank
  have := flip_rank_le f
  omega

theorem rank_le_balanced (f : X → Y → Bool) : (bitMatrix f).rank ≤ balancedRank f / 2 + 1 := by
  have h := flip_rank_le (flipBits f)
  rw [flipBits_flip] at h
  unfold balancedRank
  omega

theorem bit_rank_zero (f : X → Y → Bool) :
    (bitMatrix f).rank = 0 ↔ ∀ x y, f x y = false := by
  let _ := Fintype.ofFinite X
  constructor
  · intro h x y
    rw [← Matrix.finrank_span_range_col,Submodule.finrank_eq_zero] at h
    have hz : (bitMatrix f).col y ∈ Submodule.span ℝ (Set.range (bitMatrix f).col) :=
      Submodule.subset_span (Set.mem_range_self _)
    rw [h,Submodule.mem_bot] at hz
    have hx : bitMatrix f x y = 0 := congrFun hz x
    cases he : f x y <;> simp [he] at hx ⊢
  intro h
  have he : bitMatrix f = 0 := by ext i j; simp [h]
  rw [he,Matrix.rank_zero]

theorem balancedRank_zero (f : X → Y → Bool) :
    balancedRank f = 0 ↔ ∃ b : Bool, ∀ x y, f x y = b := by
  constructor
  · intro h
    unfold balancedRank at h
    by_cases hz : (bitMatrix f).rank = 0
    · exact ⟨false,(bit_rank_zero f).mp hz⟩
    have hh := (bit_rank_zero (flipBits f)).mp (by omega)
    exact ⟨true,fun x y => by simpa [flipBits] using hh x y⟩
  rintro ⟨b,h⟩
  have h₁ := bit_block_rank id id (f := f) h
  have h₂ := bit_block_rank id id (f := flipBits f) (b := !b) (fun i j => by simp [flipBits,h])
  change (bitMatrix f).rank ≤ b.toNat at h₁
  change (bitMatrix (flipBits f)).rank ≤ (!b).toNat at h₂
  unfold balancedRank
  cases b <;> simp only [Bool.not_true,Bool.not_false,Bool.toNat_true,Bool.toNat_false] at h₁ h₂ <;>
    omega

/-- Restriction is monotone when only the original row type is
finite. Repetitions in either direction are unrestricted. -/
theorem rank_input_le {K : Type} [Field K] (A : Matrix X Y K) (r : U → X) (c : V → Y) :
    (A.submatrix r c).rank ≤ A.rank := by
  let _ := Fintype.ofFinite X
  have hs : Submodule.span K (Set.range (A.submatrix id c).col) ≤
      Submodule.span K (Set.range A.col) :=
    Submodule.span_mono (Set.range_comp_subset_range c A.col)
  have h₁ := Submodule.finrank_mono hs
  rw [Matrix.finrank_span_range_col,Matrix.finrank_span_range_col] at h₁
  exact le_trans (Nat.le.intro (rank_restrict_rows (A.submatrix id c) r)) h₁

theorem balancedRank_submatrix (f : X → Y → Bool) (r : U → X) (c : V → Y) :
    balancedRank (fun i j => f (r i) (c j)) ≤ balancedRank f :=
  Nat.sub_le_sub_right (Nat.add_le_add (rank_input_le (bitMatrix f) r c)
    (rank_input_le (bitMatrix (flipBits f)) r c)) _

/-- Cross inequality for the colour-symmetric rank, with no additive constant. -/
theorem balancedRank_cross (f : X → Y → Bool) (r : U → X) (c : V → Y) :
    balancedRank (fun i y => f (r i) y) + balancedRank (fun x j => f x (c j)) ≤
      balancedRank f + balancedRank (fun i j => f (r i) (c j)) := by
  let R := fun i y => f (r i) y
  let C := fun x j => f x (c j)
  let B := fun i j => f (r i) (c j)
  have h₁ : balancedRank R ≤ balancedRank f := balancedRank_submatrix f r id
  have h₂ : balancedRank C ≤ balancedRank f := balancedRank_submatrix f id c
  have h₃ : (bitMatrix R).rank + (bitMatrix C).rank ≤ (bitMatrix f).rank + (bitMatrix B).rank :=
    rank_cross (bitMatrix f) r c
  have h₄ : (bitMatrix (flipBits R)).rank + (bitMatrix (flipBits C)).rank ≤
      (bitMatrix (flipBits f)).rank + (bitMatrix (flipBits B)).rank :=
    rank_cross (bitMatrix (flipBits f)) r c
  change balancedRank R + balancedRank C ≤ balancedRank f + balancedRank B
  unfold balancedRank at h₁ h₂ ⊢
  omega

theorem balancedRank_mono_cross [Finite U] {f : X → Y → Bool} {b : Bool}
    (r : U → X) (c : V → Y) (h : ∀ i j, f (r i) (c j) = b) :
    balancedRank (fun i y => f (r i) y) + balancedRank (fun x j => f x (c j)) ≤
      balancedRank f := by
  have hc : balancedRank (fun i j => f (r i) (c j)) = 0 :=
    (balancedRank_zero _).mpr ⟨b,h⟩
  have hh := balancedRank_cross f r c
  rwa [hc,Nat.add_zero] at hh

theorem balancedRank_drop [Finite U] {f : X → Y → Bool} {b : Bool}
    (r : U → X) (c : V → Y) (h : ∀ i j, f (r i) (c j) = b) :
    balancedRank (fun i y => f (r i) y) ≤ balancedRank f / 2 ∨
      balancedRank (fun x j => f x (c j)) ≤ balancedRank f / 2 := by
  have := balancedRank_mono_cross r c h
  omega

end LogRank
