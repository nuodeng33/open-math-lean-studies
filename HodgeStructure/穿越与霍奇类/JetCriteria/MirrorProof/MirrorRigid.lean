import MirrorLocal

namespace Mirror
namespace Atlas
namespace MapData
variable {K I : Type*} [Field K] {C : Atlas K I} {m : ℕ}
    (X Y : C.MapData (m+4))

/-- Off poles the equality reads off two integers.
    One may supply either root detection (odd case) or the first
    nontrivial projective period order (even case). -/
structure Match : Prop where
  order : ∀ i ∉ C.poles, (m+2)*X.ram i + Y.root i = (m+2)*Y.ram i + X.root i
  read : ∀ i ∉ C.poles,
      (X.root i = 0 ↔ Y.root i = 0) ∨ X.ram i = Y.ram i

variable {X Y}

namespace Match
variable (H : X.Match Y)

include H

theorem finite (i : I) (hi : i ∉ C.poles) :
    X.ram i = Y.ram i ∧ X.root i = Y.root i :=
  orders m _ _ _ _ (X.rootType i hi) (Y.rootType i hi) (H.read i hi) (H.order i hi)

theorem all_orders (i : I) : C.ord i (X.ratio Y) = 0 := by
  rw [ratio,C.odiv _ _ _ (div_ne_zero X.good Y.good) (pow_ne_zero _ (X.slopeNe Y)),
      C.odiv _ _ _ X.good Y.good,C.opow _ _ _ (X.slopeNe Y),X.ord_slope]
  by_cases h : i ∈ C.poles
  · rw [X.pole i h,Y.pole i h,X.poleD i h,Y.poleD i h]
    ring
  · rw [X.regular i h, Y.regular i h, X.localD i h, Y.localD i h,
        (H.finite i h).1, (H.finite i h).2]
    ring

variable [CharZero K]

theorem pole_orders (i : I) (hi : i ∈ C.poles) : X.ram i = Y.ram i := by
  have hdegree : ∑ j ∈ C.poles, X.ram j = ∑ j ∈ C.poles, Y.ram j := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < m+4 by omega)
    rw [← X.degree, ← Y.degree]
    exact Finset.sum_congr rfl fun j hj => (H.finite j (X.disjoint j hj)).2
  refine common C.poles X.ram Y.ram (m+4) (by omega) (fun j _ => X.ramPos j)
    X.hasPole hdegree (X.ratio Y) ?_ i hi
  intro j hj
  exact ((C.constant _ (X.ratioNe Y) H.all_orders).2 j).symm.trans (X.atPole Y j hj)

theorem quotient : X.ratio Y = 1 := by
  obtain ⟨i,hi⟩ := C.full
  rw [← (C.constant _ (X.ratioNe Y) H.all_orders).2 i, X.atPole Y i hi,
      H.pole_orders i hi, div_self (Nat.cast_ne_zero.mpr (Y.ramPos i)), one_pow]

theorem flat : C.F.D (X.slope Y) = 0 := by
  apply (C.constant _ (X.slopeNe Y) ?_).1
  intro i
  rw [X.ord_slope]
  by_cases h : i ∈ C.poles
  · rw [X.poleD i h, Y.poleD i h, H.pole_orders i h, sub_self]
  · rw [X.localD i h, Y.localD i h, (H.finite i h).1, sub_self]

theorem rigidity :
    X.x = X.slope Y * Y.x ∧
    (X.slope Y)^(m+4) = 1 ∧ X.x^(m+4) = Y.x^(m+4) := by
  refine C.F.rigid X.x Y.x (X.slope Y) (m+2) H.flat (X.slopeNe Y) Y.dx ?_ ?_
  · rw [slope, div_mul_cancel₀ _ Y.dx]
  · have h := H.quotient
    rw [ratio, div_eq_one_iff_eq (pow_ne_zero _ (X.slopeNe Y)), div_eq_iff Y.good] at h
    exact h

end Match
end MapData
end Atlas
end Mirror
