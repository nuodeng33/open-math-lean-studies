import SymCostCommon

namespace SymCost
open Finset

variable {n h : ℕ} {P A : Point n} {S : Finset (Point n)}

def hold (h a : ℕ) : ℕ :=
   ∑ k ∈ range (h+1), a.choose k * (2*h-a).choose (h-k) * (6*(2*k-a)-4)

def bonus (A P : Point n) := 6*(2*#(P ∩ A)-#A)-4

theorem bonus_total (A : Point n) (hn : n=2*h) :
    ∑ P ∈ cloud n h, bonus A P = hold h #A := by
  have hmaps (P : Point n) (hp : P ∈ cloud n h) : #(P ∩ A) ∈ range (h+1) :=
    mem_range.mpr (Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans
      (cloud_iff.mp hp).le))
  rw [← sum_fiberwise_of_maps_to (g:=fun P => #(P ∩ A)) hmaps]
  apply sum_congr rfl
  intro k hk
  have he : ∀ P ∈ stratum h A k, bonus A P = 6*(2*k-#A)-4 :=
    fun P hp => by rw [bonus,(mem_filter.mp hp).2]
  change (∑ P ∈ stratum h A k, bonus A P) = _
  rw [sum_eq_card_nsmul he,stratum_card _ (Nat.le_of_lt_succ (mem_range.mp hk)),smul_eq_mul,
    show n-#A=2*h-#A by omega]

theorem score_bonus (A : Point n) (hn : n=2*h) (hp : P ∈ cloud n h) :
    3*score (vector A) P - 4 ≤ (bonus A P:ℚ) := by
  rw [corner_score A hn hp,bonus]
  have h2 : 2*#(P ∩ A) ≤ (2*#(P ∩ A)-#A) + #A := by omega
  have h3 : 6*(2*#(P ∩ A)-#A) ≤ (6*(2*#(P ∩ A)-#A)-4)+4 := by omega
  have hh : 2*(#(P ∩ A):ℚ) ≤ ((2*#(P ∩ A)-#A:ℕ):ℚ) + #A := by exact_mod_cast h2
  have hu : 6*((2*#(P ∩ A)-#A:ℕ):ℚ) ≤ ((6*(2*#(P ∩ A)-#A)-4:ℕ):ℚ)+4 := by
    exact_mod_cast h3
  linarith only [hh,hu]

theorem charge_corner (A : Point n) (hn : n=2*h) (hs : S ⊆ cloud n h) :
    3*sweep S (vector A) ≤ 4*(#S:ℚ) + hold h #A := by
  have hu := sum_le_sum (s:=S) (fun P hP => score_bonus A hn (hs hP))
  have he := sum_le_sum_of_subset_of_nonneg (f:=fun P => (bonus A P:ℚ))
    hs (fun _ _ _ => Nat.cast_nonneg _)
  rw [← Nat.cast_sum (cloud n h),bonus_total A hn] at he
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum] at hu
  unfold sweep
  linarith only [hu,he]

theorem six_charge (a : ℕ) (ha : a≤6) :
    hold 3 a ≤ 32 ∧ (a=1 ∨ a=5 → hold 3 a ≤ 20) ∧
    (a≠3 → room 3 a ≤ 20) ∧ (a=2 ∨ a=4 → room 3 a ≤ 16) ∧ room 3 a ≤ 24 := by
  have hx : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [room,hold,sum_range_succ,sum_range_zero] <;> decide

variable {S : Finset (Point 6)}
theorem row_capacity (hs : S ⊆ cloud 6 3) (x : Vec 6) (hx : Bounded x) :
    sweep S x ≤ 24 ∧ 3*sweep S x ≤ 4*(#S:ℚ)+32 := by
  obtain ⟨A,hA⟩ := to_corner S x hx
  have hh : #A ≤ 6 := by simpa using card_le_univ A
  have hp := six_charge #A hh
  have h1 : (hold 3 #A:ℚ) ≤ 32 := by exact_mod_cast hp.1
  have h2 : (room 3 #A:ℚ) ≤ 24 := by exact_mod_cast hp.2.2.2.2
  exact ⟨hA.trans ((winner_bound A rfl hs).1.trans h2),
    by linarith only [hA,h1,charge_corner A rfl hs]⟩

end SymCost
