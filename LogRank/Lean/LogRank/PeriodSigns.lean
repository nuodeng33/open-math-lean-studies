module

public import LogRank.PeriodPair

/-! Real sign characters, translated sets, and subgroups of a binary group. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {A B I J G X Y : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  [Fintype G] [Fintype X] [Fintype Y] {p q k t n : ℕ}

variable [AddCommGroup G]
variable {χ : I → G → ℝ} {H : AddSubgroup G} {S U : Finset G}

structure Signs (χ : I → G → ℝ) : Prop where
  sq : ∀ i x, χ i x * χ i x = 1
  add : ∀ i x y, χ i (x+y) = χ i x * χ i y
  sum : ∀ x y, ∑ i, χ i x * χ i y = if x=y then (Fintype.card I:ℝ) else 0

omit [Fintype G] in
theorem Signs.cases (h : Signs χ) (i : I) (x : G) :
    χ i x = 1 ∨ χ i x = -1 := by
  have he : (χ i x - 1) * (χ i x + 1) = 0 := by linarith only [h.sq i x]
  exact (mul_eq_zero.mp he).imp sub_eq_zero.mp (fun e => by linarith only [e])

omit [Fintype G] in
theorem Signs.zero (h : Signs χ) (i : I) : χ i 0 = 1 := by
  have hh := h.add i 0 0
  rw [zero_add,h.sq] at hh
  exact hh

def points (H : AddSubgroup G) : Finset G := univ.filter fun x => x ∈ H
def move (u : G) (S : Finset G) := S.image (u + ·)

@[simp] theorem mem_points {x : G} : x ∈ points H ↔ x ∈ H := by simp [points]

theorem has_zero (H : AddSubgroup G) : (points H).Nonempty :=
  ⟨0,mem_points.mpr H.zero_mem⟩

theorem all_points (G : Type) [Fintype G] [AddCommGroup G] :
    points (⊤ : AddSubgroup G) = univ := by ext; simp

omit [Fintype G] in
theorem move_card (u : G) (S : Finset G) : (move u S).card = S.card :=
  card_image_of_injective _ (add_right_injective u)

omit [Fintype G] in
theorem move_mem {x u : G} (hx : x ∈ S) : u+x ∈ move u S :=
  mem_image_of_mem _ hx

omit [Fintype G] in
theorem move_avg (u : G) (S : Finset G) (f : G → ℝ) :
    avg (move u S) f = avg S (fun x => f (u+x)) := by
  rw [avg,avg,move_card,move,sum_image (add_right_injective _).injOn]

omit [Fintype G] in
theorem move_sign (h : Signs χ) (i : I) (u : G) (S : Finset G) :
    |avg (move u S) (χ i)| = |avg S (χ i)| := by
  rw [move_avg]
  simp only [h.add,avg_mul,abs_mul]
  rcases h.cases i u with he|he <;> simp [he]

def Diffs (S : Finset G) (H : AddSubgroup G) :=
  ∀ x ∈ S, ∀ y ∈ S, x+y ∈ H

theorem Diffs.le (h : Diffs S H) (hs : S.Nonempty) : S.card ≤ (points H).card := by
  obtain ⟨u,hu⟩ := hs
  rw [← move_card u]
  apply card_le_card
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact mem_points.mpr (h u hu y hy)

end LogRank.Periods
