module

public import LogRank.ErrorPenalty

/-! The loss on the retained rectangle is paid against the
original number of errors, even if every error was retained. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SparsePhase

open LogRank.Positive Finset
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {b : Bool} {B d R : ℕ}

theorem fall (f : X → Y → Bool) (b : Bool) (hb : 0 < B) (d : ℕ) :
    area X Y - (1+(d:ℝ)/8)*misses f univ univ b ≤
      box (damp f b B ^ trials B * score f (8*d) b) univ univ := by
  have he : area X Y = ∑ _ : X, ∑ _ : Y, (1:ℝ) := by simp [area]
  rw [he,miss_total]
  simp only [mul_sum,← sum_sub_distrib,box,Pi.mul_apply,Pi.pow_apply,damp,entry,score]
  push_cast
  exact sum_le_sum fun x _ => sum_le_sum fun y _ => penalty b (f x y) hb d

omit [Fintype X] [Fintype Y] in
theorem count_inside (f : X → Y → Bool) (b : Bool) (A : Finset X) (D : Finset Y) :
    misses (block f A D) univ univ b = misses f A D b := by
  rw [← SignTest.miss_ambient]
  have he {I : Type} (S : Finset I) : ambient (univ : Finset ↥S) = S := by
    ext x
    rw [mem_ambient]
    exact ⟨fun h => Sparse.ambient_subset _ (mem_ambient.mpr h),
      fun hx => ⟨⟨x,hx⟩,mem_univ _,rfl⟩⟩
  rw [he,he]

theorem count_le (f : X → Y → Bool) (b : Bool) (A : Finset X) (D : Finset Y) :
    misses (block f A D) univ univ b ≤ misses f univ univ b := by
  rw [count_inside]
  apply (Nat.cast_le (α := ℝ)).mp
  rw [← count,← count]
  exact Coupling.submass (v := fun x y => error f b x y)
    (fun x y => by rw [entry]; split <;> norm_num) A D

theorem floor_price (h : SparseAt f b d) (hd : 0 < d)
    (A : Finset X) (D : Finset Y)
    (hs : 3*(Fintype.card X*Fintype.card Y) ≤ 4*(A.card*D.card)) :
    area X Y ≤ 8*(area ↥A ↥D - (1+(d:ℝ)/8)*misses (block f A D) univ univ b) := by
  have ha : (3:ℝ)*area X Y ≤ 4*area ↥A ↥D := by
    unfold area
    rw [Fintype.card_coe,Fintype.card_coe]
    exact_mod_cast hs
  have ht : (2:ℝ)*d*misses (block f A D) univ univ b ≤ area X Y := by
    unfold area
    exact_mod_cast (Nat.mul_le_mul_left (2*d) (count_le f b A D)).trans h
  have hp : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hh := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ)
    (misses (block f A D) univ univ b)) hp
  linarith only [ha,ht,hh,show 0 ≤ area X Y by unfold area; positivity]

end LogRank.SparsePhase
