import KSFinalSwitch

namespace KSFinal
noncomputable section
open Polynomial
namespace Forms

variable {K : Type*} [Field K] [CharZero K]

def offsets : Fin 8 → ℚ × ℚ :=
  ![(-16,-2),(-8,-2),(0,-2),(8,-2),(-12,2),(-4,2),(4,2),(16,30)]

def exceptional : Finset ℚ := {-5,-3,-1,1,3,5,-3/4,-1/2,-1/4,-5/7,-3/7}

def bill (q : ℚ) := if q = -1 then 4 else if q = 1 then 5 else if q = -3 ∨ q = 3 then 6 else 7

set_option maxHeartbeats 1200000 in
theorem all_intersections : ∀ i j : Fin 8, i ≠ j →
    ((offsets i).1 ≠ (offsets j).1 ∧ (offsets i).2 = (offsets j).2) ∨
    ((offsets i).2 ≠ (offsets j).2 ∧
      ((offsets j).1-(offsets i).1)/((offsets i).2-(offsets j).2) ∈ exceptional) := by
  decide +kernel

theorem exceptional_count : ∀ q ∈ exceptional, (rootsFor q).toFinset.card = bill q := by
  decide +kernel

def rowValue (a : K) (i : Fin 8) := ((offsets i).1 : K)+((offsets i).2 : K)*a

omit [CharZero K] in
theorem row_list (a : K) : rootsFor a = List.ofFn (rowValue a) := by
  norm_num [List.ofFn_succ,offsets,rowValue,rootsFor,evenRoots,sub_eq_add_neg]

theorem generic_injective (a : K) (ha : ∀ q ∈ exceptional, a ≠ q) :
    Function.Injective (rowValue a) := by
  intro i j he
  by_contra hne
  unfold rowValue at he
  rcases all_intersections i j hne with ⟨h,h'⟩|⟨h,h'⟩
  · rw [h'] at he
    exact h (Rat.cast_injective (add_right_cancel he))
  · apply ha _ h'
    push_cast
    have hn := sub_ne_zero.mpr ((Rat.cast_injective (α := K)).ne h)
    rw [eq_div_iff hn]
    calc
      _ = (((offsets i).1:K) + (offsets i).2*a) - ((offsets i).1:K) -
        (offsets j).2*a := by ring
      _ = _ := by rw [he]; ring

variable [DecidableEq K]

theorem generic_count (a : K) (ha : ∀ q ∈ exceptional, a ≠ q) :
    (rootsFor a).toFinset.card = 8 := by
  have hs : (rootsFor a).toFinset = Finset.univ.image (rowValue a) := by
    ext x
    rw [row_list,List.mem_toFinset,List.mem_ofFn,Finset.mem_image]
    simp only [Finset.mem_univ,true_and]
  rw [hs,Finset.card_image_of_injective _ (generic_injective a ha), Finset.card_univ,Fintype.card_fin]

theorem special_count (q : ℚ) (hq : q ∈ exceptional) :
    (rootsFor (q:K)).toFinset.card = bill q := by
  have hs : (rootsFor (q:K)).toFinset = (rootsFor q).toFinset.image (fun t : ℚ => (t:K)) := by
    have hl : rootsFor (q:K) = (rootsFor q).map (fun t : ℚ => (t:K)) := by
      simp [rootsFor,evenRoots]
    ext x
    simp [hl]
  rw [hs, Finset.card_image_of_injective _ Rat.cast_injective,exceptional_count q hq]

end Forms
end
end KSFinal
