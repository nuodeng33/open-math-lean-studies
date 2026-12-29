module

public import LogRank.PeriodSigns

/-! A balanced split of a subgroup by any nonconstant sign character. -/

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

def trivialOn (χ : I → G → ℝ) (H : AddSubgroup G) (i : I) :=
  ∀ x ∈ H, χ i x = 1

def cut (h : Signs χ) (H : AddSubgroup G) (i : I) : AddSubgroup G where
  carrier := {x | x ∈ H ∧ χ i x = 1}
  zero_mem' := ⟨H.zero_mem,h.zero i⟩
  add_mem' := fun {x y} hx hy =>
    ⟨H.add_mem hx.1 hy.1,by rw [h.add,hx.2,hy.2,mul_one]⟩
  neg_mem' := by
    intro x hx
    have hh := h.add i (-x) x
    rw [neg_add_cancel,h.zero,hx.2,mul_one] at hh
    exact ⟨H.neg_mem hx.1,hh.symm⟩

omit [Fintype G] in
theorem other (h : Signs χ) {i : I} (hi : ¬trivialOn χ H i) : ∃ x ∈ H, χ i x = -1 := by
  unfold trivialOn at hi
  push Not at hi
  obtain ⟨x,hx,he⟩ := hi
  exact ⟨x,hx,(h.cases i x).resolve_left he⟩

theorem move_subgroup (hG : Spread.Binary G) {x : G} (hx : x ∈ H) :
    move x (points H) = points H := by
  ext y
  constructor
  · intro hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact mem_points.mpr (H.add_mem hx (mem_points.mp hz))
  intro hy
  exact mem_image.mpr ⟨x+y,mem_points.mpr (H.add_mem hx (mem_points.mp hy)),
    Spread.cancel2 hG x y⟩

theorem freq_avg (hG : Spread.Binary G) (h : Signs χ) {i : I}
    (hi : ¬trivialOn χ H i) : avg (points H) (χ i) = 0 := by
  obtain ⟨x,hx,he⟩ := other h hi
  have hh := move_avg x (points H) (χ i)
  rw [move_subgroup hG hx] at hh
  simp only [h.add,he,avg_mul] at hh
  linarith only [hh]

theorem half (hG : Spread.Binary G) (h : Signs χ) {i : I}
    (hi : ¬trivialOn χ H i) : (points H).card = 2 * (points (cut h H i)).card := by
  obtain ⟨x,hx,he⟩ := other h hi
  let S := points (cut h H i)
  have hp (y : G) : y ∈ S ↔ y ∈ H ∧ χ i y = 1 := mem_points
  have ha : points H = S ∪ move x S := by
    ext y
    rw [mem_points,mem_union]
    constructor
    · intro hy
      rcases h.cases i y with hh|hh
      · exact Or.inl ((hp y).mpr ⟨hy,hh⟩)
      exact Or.inr (mem_image.mpr ⟨x+y,(hp _).mpr
        ⟨H.add_mem hx hy,by rw [h.add,he,hh];norm_num⟩,Spread.cancel2 hG x y⟩)
    rintro (hy|hy)
    · exact ((hp y).mp hy).1
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact H.add_mem hx ((hp _).mp hz).1
  have hd : Disjoint S (move x S) := by
    apply disjoint_left.mpr
    intro z hz hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    have e := ((hp _).mp hz).2
    rw [h.add,he,((hp _).mp hy).2] at e
    norm_num at e
  rw [ha,card_union_of_disjoint hd,move_card,two_mul]

end LogRank.Periods
