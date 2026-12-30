import WeaveRate

namespace FiniteHodge
open Finset
noncomputable section
variable {I : Type*} [Fintype I]
variable {B : Type*}
def flatOn (b : I → B) (t : I → ℤ) := ∀ i j, b i = b j → t i = t j

def oneRow [DecidableEq I] [DecidableEq B] (b : I → B) (xy : I × I) (i : I) :=
  (1:ℤ) + if b xy.1 = b xy.2 then
    (if xy.1 = i then 1 else 0) - (if xy.2 = i then 1 else 0) else 0

variable [DecidableEq I] [DecidableEq B]
def table (b : I → B) := (univ : Finset (I × I)).toList.map (oneRow b)

theorem oneRowDot (b : I → B) (x y : I) (t : I → ℤ) :
    dot (oneRow b (x,y)) t = (∑ i,t i) + if b x = b y then t x - t y else 0 := by
  by_cases h : b x = b y
  · simp only [dot,oneRow,h,ite_true,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib,
      ite_mul,one_mul,zero_mul]
    simp
  · simp [dot,oneRow,h]

theorem twoBound (b : I → B) : digits (table b) 2 := by
  intro a ha i
  obtain ⟨⟨x,y⟩,_,rfl⟩ := List.mem_map.mp ha
  unfold oneRow
  dsimp
  split_ifs <;> omega

theorem tableKernel (b : I → B) (t : I → ℤ) :
    balanced (table b) t ↔ (∑ i,t i) = 0 ∧ flatOn b t := by
  constructor
  · rintro ⟨hz,ha⟩
    refine ⟨hz,?_⟩
    intro i j he
    have h := ha (oneRow b (i,j)) (by simp [table])
    rw [oneRowDot,hz,zero_add,ite_eq_left he] at h
    exact sub_eq_zero.mp h
  · rintro ⟨hz,h⟩
    refine ⟨hz,?_⟩
    intro a ha
    obtain ⟨⟨i,j⟩,_,rfl⟩ := List.mem_map.mp ha
    rw [oneRowDot,hz,zero_add]
    split
    · rename_i he
      exact sub_eq_zero.mpr (h i j he)
    · rfl

theorem tableMoments {b : I → B} {t : I → ℤ} (h : flatOn b t)
    (a : I → ℤ) (ha : a ∈ table b) :
    dot a (fun i => |t i|) = size t := by
  obtain ⟨⟨i,j⟩,_,rfl⟩ := List.mem_map.mp ha
  rw [oneRowDot]
  split
  · rename_i he
    simp only [size,h i j he,sub_self,add_zero]
  · exact add_zero _

end
end FiniteHodge
