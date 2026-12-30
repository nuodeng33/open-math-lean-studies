import WeaveCurve

namespace FiniteHodge
open Finset
noncomputable section
variable {I : Type*} [Fintype I]
variable {B : Type*} [DecidableEq B] [DecidableEq I]

def edgeVector (b : I → B) (i : I) (xy : I × I) : ℚ :=
  if b xy.1 = b xy.2 then
    (if xy.1 = i then 1 else 0) - (if xy.2 = i then 1 else 0)
  else 0

omit [Fintype I] in
theorem nonzeroColumn {b : I → B}
    (hb : ∀ i, ∃ j, b j = b i ∧ i ≠ j) (i : I) :
    edgeVector b i ≠ 0 := by
  obtain ⟨j,hj,hij⟩ := hb i
  intro hz
  simpa [edgeVector,hj,hij.symm] using congrFun hz (i,j)

theorem edgeDot (b : I → B) (t : I → ℚ) (x y : I) :
    qdot (fun i => edgeVector b i (x,y)) t =
      if b x = b y then t x - t y else 0 := by
  by_cases h : b x = b y
  · simp only [qdot,edgeVector,h,ite_true,sub_mul,sum_sub_distrib,ite_mul,
      one_mul,zero_mul]
    simp
  · simp [qdot,edgeVector,h]

theorem edgeEq (b : I → B) (t : I → ℚ) :
    (∀ a ∈ rows (edgeVector b), qdot a t = 0) ↔
    ∀ x y, b x = b y → t x = t y := by
  constructor
  · intro h x y he
    have H := h _ ((rowMem (edgeVector b) _).mpr ⟨(x,y),rfl⟩)
    rw [edgeDot,ite_eq_left he] at H
    exact sub_eq_zero.mp H
  · intro h a ha
    obtain ⟨⟨x,y⟩,rfl⟩ := (rowMem _ _).mp ha
    rw [edgeDot]
    split
    · rename_i he
      exact sub_eq_zero.mpr (h x y he)
    · rfl

theorem allOrNone (b : I → B) (s : Set I) :
    ¬LinearIndependent ℚ (fun i : s => edgeVector b i) ↔
    ∃ i, ∀ j, b j = b i → j ∈ s := by
  rw [←matrixDep]
  unfold qDep
  simp only [edgeEq]
  constructor
  · rintro ⟨t,ht,hs,h⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ht
    refine ⟨i,?_⟩
    intro j hj
    by_contra hz
    exact hi ((h j i hj).symm.trans (hs j hz))
  · rintro ⟨i,hi⟩
    refine ⟨fun j => if b j = b i then 1 else 0,?_,?_,?_⟩
    · intro h
      simpa using congrFun h i
    · intro j hj
      exact ite_eq_right (fun he => hj (hi j he))
    · intro x y h
      simp only [h]

end
end FiniteHodge
