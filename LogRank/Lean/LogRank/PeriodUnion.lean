module

public import LogRank.PeriodSparse

/-! A common family of vectors tested against direction-dependent unions of subspaces. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {A B I J G X Y : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  [Fintype G] [Fintype X] [Fintype Y] {p q k t n : ℕ}

open Module
variable [AddCommGroup G] {χ : I → G → ℝ} {B S : Finset G} {h c m : ℕ}

omit [Fintype G] in
theorem frequent_read (hs : S.Nonempty) (hb : B.Nonempty)
    (R : G → G → Prop)
    (hr : ∀ y ∈ S, B.card ≤ 2 * (B.filter (R y)).card)
    {E : G → Matrix J J ℝ} (v : G → J → ℝ)
    (hn : ∀ x w, 0 ≤ response (E x) w)
    (hp : ∀ y ∈ S, ∀ z ∈ B, R y z → 1/2 ≤ response (E (y+z)) (v y)) :
    1/8 ≤ read S v (smooth B E) 0 := by
  rw [read,← avg_const hs (1/8)]
  apply avg_mono
  intro y hy
  rw [add_zero,smooth_response,avg,le_div_iff₀ (card_real hb)]
  have hh : (B.card:ℝ) ≤ 2 * ((B.filter (R y)).card:ℝ) := by
    exact_mod_cast hr y hy
  calc
    _ ≤ ∑ _ ∈ B.filter (R y), (1/2:ℝ) := by
      rw [sum_const,nsmul_eq_mul]
      linarith only [hh,Nat.cast_nonneg (α := ℝ) B.card]
    _ ≤ ∑ z ∈ B.filter (R y), response (E (y+z)) (v y) :=
      sum_le_sum (fun z hz => hp y hy z (mem_filter.mp hz).1 (mem_filter.mp hz).2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => hn _ _)

theorem union_increment [Nonempty I] (hG : Spread.Binary G) (hχ : Signs χ)
    (hh : 0 < h) (hb : B.Nonempty) (hn : Fintype.card G ≤ 2^n * B.card)
    (hs : S.Nonempty) (hd : Fintype.card G ≤ t * S.card)
    (ht : 4096 * t * h^m ≤ 2^(2*2^k))
    {u : G → Fin h → ℝ} (hu : ∀ y ∈ S, en (u y) = 1) (hthin : Thin m S u)
    (R : G → G → Prop) (hr : ∀ y ∈ S, B.card ≤ 2*(B.filter (R y)).card)
    (hc : 64*Fintype.card A ≤ 2^m)
    (ha : ∀ x, ∃ U : A → Angle.Functions (Fin h),
      (∀ i, 8*finrank ℝ (U i) ≤ h) ∧
      ∀ y ∈ S, ∀ z ∈ B, y+z = x → R y z → ∃ i, u y ∈ U i) :
    ∃ (H : AddSubgroup G) (x : G),
      Fintype.card G ≤ 2^(2*(1+n*sampleSize (2^k))) * (points H).card ∧
      2 * B.card * (points H).card < Fintype.card G * (sectionAt B H x).card := by
  let : Nonempty (Fin h) := ⟨⟨0,hh⟩⟩
  choose U hdim hx using ha
  choose E he hsym hnn hlow hhigh using fun x => union_effect hs hu hthin (U x) (hdim x) hc
  let v := fun y => mono (u y) m
  have hv (y) (hy : y ∈ S) : en (v y) ≤ 1 := by
    unfold v
    rw [en_mono,hu _ hy,one_pow]
  refine increment hG hχ he hsym hb hn hs hd ?_ hv (fun x y => hnn x (v y)) hlow
    (frequent_read hs hb R hr v hnn ?_)
  · simpa only [Fintype.card_fun,Fintype.card_fin] using ht
  intro y hy z hz hyz
  obtain ⟨i,hi⟩ := hx (y+z) y hy z hz rfl hyz
  exact hhigh (y+z) y hy i hi

end LogRank.Periods
