import KSFullRead
import KSFullSpin

namespace KSFull
open Finset

/-- Four interior columns must be filled in every channel. An exponential
term adding v exterior Y letters brings v extra rows, while s retained X
letters use s extra exterior columns. -/
theorem admissible (n : ℕ) (s v : R → ℕ)
    (h : ∀ j, n + v j = 4 + s j) (h4 : (∑ j, (s j + v j)) ≤ 4) :
    (n = 3 ∧ (∀ j, s j = 0 ∧ v j = 1)) ∨
    (n = 4 ∧ (∀ j, s j = v j) ∧ (∑ j, s j) ≤ 2) ∨
    (n = 5 ∧ (∀ j, s j = 1 ∧ v j = 0)) := by
  simp only [Fin.sum_univ_four] at h4 ⊢
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  by_cases h3' : n = 3
  · left
    refine ⟨h3',?_⟩
    intro j
    fin_cases j <;> simp <;> omega
  by_cases h4' : n = 4
  · right
    left
    exact ⟨h4',fun j => by specialize h j; omega, by omega⟩
  right
  right
  refine ⟨by omega,?_⟩
  intro j
  fin_cases j <;> simp <;> omega

theorem f0 (u : List Affine) :
   add4 (fun A _ => A.det ^ 4) u = on (read4 u) (fun w => w.m ^ 4) := by
  apply r4
  · intros
    rfl
  · intro q
    norm_num

theorem f2 (a b : W) (u : List Affine) :
   add4 (fun A X0 => d2 A X0 a b) u =
       on (read4 u) (fun w => 2 * (w.m^3 * qform w.q a b)) := by
  apply r4
  · exact fun A X0 => assemble2 A X0 _ _
  · intro q
    norm_num

theorem f4 (a b c d : W) (u : List Affine) :
   add4 (fun A X0 => d4 A X0 a b c d) u =
       on (read4 u) (fun w => 2^2 * (w.m^2 * square (qform w.q) a b c d)) := by
  apply r4
  · exact fun A X0 => assemble4 A X0 _ _ _ _
  · intro q
    norm_num

theorem linearSum (xs : List Mixed) (a b : W) :
    (xs.map (fun w => w.m^3 * qform w.q a b)).sum =
      qform (fun i => (xs.map (fun w => w.m^3 * w.q i)).sum) a b := by
  induction xs with
  | nil => simp [qform]
  | cons v xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    simp only [qform,add_mul,sum_add_distrib,mul_sum,mul_assoc]

def total0 := (all.map fun u => raw0 u).sum
def total2 (a b : W) := (all.map fun u => raw2 u a b).sum
def total4 (a b c d : W) := (all.map fun u => raw4 u a b c d).sum

theorem transform0 : total0 = coeff0 := by
  simp only [total0,raw0,f0,List.sum_map_mul_left,sumOn]
  rfl

theorem transform2 (a b : W) : total2 a b = coeff2 a b := by
  simp only [total2,raw2,f2,List.sum_map_mul_left,sumOn,linearSum,coeff2,mul_assoc]
  rfl

theorem transform4 (a b c d : W) : total4 a b c d = coeff4 a b c d := by
  simp only [total4,raw4,r3,r5,f4,List.sum_map_add,List.sum_map_mul_left,sumOn,coeff4,mul_assoc]
  rfl

def transformed (a b c d : W) := total4 a b c d / 4096

theorem transformedEq : transformed = z := by
  funext a b c d
  rw [transformed,z,transform4]

theorem rawPacket :
    total0 = 4 * 2^8 * 29696 ∧
    (∀ a b, total2 a b = 0) ∧
    (∀ a b c d, total4 a b c d =
        4096 * (-5632*omega a b c d - 1536*square (qform h3) a b c d)) ∧
    (∀ i a b c d, deriv4 (act i) (lift4 transformed) a b c d = 0) ∧
    deriv4 sep (lift4 transformed) 9 21 22 23 = 33792 := by
  simp only [transform0,transform2,transform4,transformedEq]
  exact ⟨packet.1,packet.2.1,integral,packet.2.2.2⟩

end KSFull
